import GeneralDeltaIP.FlowPiece.Center

/-! # Computing a common sum and the positive potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

namespace Code

open GroupConstrainedIP Stable TrimodularIP.Margin Certificates Terminals

variable {Ω : Type} {F : Env Ω} {n : Ω → ℕ} {e : Fin g ≃ G}
  {A : ∀ i, Atlas (n i) G}
  {X Y D : ∀ i, Finset (State (Fin (n i)))}
  {v : ∀ i, Fin (n i)} {o : ∀ i, State (Fin (n i))} {σ : Ω → G}

theorem sumExists {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) :
    ∃ i, A.SumTag o D (e i) := by
  by_cases h : Paired D
  · obtain ⟨v,p,q⟩ := h
    exact ⟨e.symm (A.tag o (v,true) + A.tag o (v,false)),fun _ ↦
      ⟨v,p,q,(e.apply_symm_apply _).symm⟩⟩
  exact ⟨e.symm 0,fun p ↦ (h p).elim⟩

def chooseSum {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) := e (pick (sumExists e A o D))

theorem chooseSum_spec {n : ℕ} (e : Fin g ≃ G) (A : Atlas n G)
    (o : State (Fin n)) (D : Finset (State (Fin n))) :
    A.SumTag o D (chooseSum e A o D) := pick_spec (sumExists e A o D)

omit [AddCommGroup G] in
theorem readTag (data : SP F (fun i ↦ (A i).input e))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (j : SP F (fun i ↦ .idx (v i).val)) (d : Bool) :
    SP F (fun i ↦ .groupIndex e ((A i).tag (o i) (v i,d))) := by
  have row := nodeRead (f := fun i x ↦ (number (n i)).table
    fun y ↦ .groupIndex e ((A i).tag x y)) data.snd.snd.snd k
  exact nodeRead (f := fun i y ↦ .groupIndex e ((A i).tag (o i) y))
    (o := fun i ↦ (v i,d)) row (WalkLP.nodeKey j d)

theorem pairValue (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (s : SP F (fun i ↦ .groupIndex e (σ i))) :
    SP F (fun i ↦ .bit (decide ((A i).SumTag (o i) (D i) (σ i)))) := by
  refine ((paired num bits).neg.disj (num.any
    (R := fun i v ↦ (v,true) ∈ D i ∧ (v,false) ∈ D i ∧
      (A i).tag (o i) (v,true) + (A i).tag (o i) (v,false) = σ i)
    ?_)).iff fun _ ↦ imp_iff_not_or.symm
  intro _ l j
  have p := readTag (data.pull l) (k.pull l) j true
  have q := readTag (data.pull l) (k.pull l) j false
  have eq := (groupMap₂ e (· + ·) p q).eq (s.pull l)
  exact (test (bits.pull l) j true).conj ((test (bits.pull l) j false).conj
    (eq.iff fun _ ↦ Fin.ext_iff.symm.trans e.symm.injective.eq_iff))

theorem common (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i))) :
    SP F (fun i ↦ .groupIndex e (chooseSum e (A i) (o i) (D i))) := by
  refine ((Run.const F g).selectIndex
    (R := fun i j ↦ (A i).SumTag (o i) (D i) (e j))
    (fun i ↦ sumExists e (A i) (o i) (D i)) ?_).congr fun _ ↦ by
      simp [Value.groupIndex,chooseSum]
  intro _ l j
  exact pairValue (σ := fun i ↦ e i.2) (num.pull l) (data.pull l)
    (bits.pull l) (k.pull l) (j.congr fun _ ↦ by simp [Value.groupIndex])

theorem potentials (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (k : SP F (fun i ↦ (number (n i)).key (o i)))
    (s : SP F (fun i ↦ .groupIndex e (σ i))) :
    SP F (fun i ↦ .labels e ((A i).potential (o i) (D i) (σ i))) := by
  refine num.vec fun _ l j ↦ ?_
  have p := readTag (data.pull l) (k.pull l) j true
  have q := readTag (data.pull l) (k.pull l) j false
  exact ((test (bits.pull l) j true).ite p
    (groupMap₂ e (· - ·) (s.pull l) q)).congr fun i ↦ by
      simp [potential,apply_ite (Value.groupIndex e)]

end Code

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
