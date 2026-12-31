import GeneralDeltaIP.FlowPiece.Geometry
import GeneralDeltaIP.FlowAtlas.Data
import GeneralDeltaIP.TrioPath.Results

/-! # Finding a center and reading the atlas -/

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

theorem nodeRead {f : ∀ i, State (Fin (n i)) → Value}
    (data : SP F (fun i ↦ (number (n i)).table (f i)))
    (key : SP F (fun i ↦ (number (n i)).key (o i))) :
    SP F (fun i ↦ f i (o i)) :=
  (data.get (i := fun i ↦ (number (n i)).e.symm (o i)) key).congr
    fun i ↦ by simp only [Equiv.apply_symm_apply]

theorem readBit {j : ∀ i, Fin (number (n i)).n}
    (data : SP F (fun i ↦ (number (n i)).bits (D i)))
    (key : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .bit (decide ((number (n i)).e (j i) ∈ D i))) :=
  (data.get key).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem test (data : SP F (fun i ↦ (number (n i)).bits (D i)))
    (key : SP F (fun i ↦ .idx (v i).val)) (a : Bool) :
    SP F (fun i ↦ .bit (decide ((v i,a) ∈ D i))) :=
  (readBit (j := fun i ↦ (number (n i)).e.symm (v i,a))
    data (WalkLP.nodeKey key a)).congr fun _ ↦ by simp

theorem difference (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i))) :
    SP F (fun i ↦ (number (n i)).bits (X i \ Y i)) := by
  refine x.len.vec fun _ l j ↦ ?_
  exact ((readBit (x.pull l) (j := fun i ↦ i.2) j).conj
    (readBit (y.pull l) (j := fun i ↦ i.2) j).neg).congr fun _ ↦
      congrArg Value.bit (decide_eq_decide.mpr mem_sdiff.symm)

def centers {n : ℕ} (A : Atlas n G) (D : Finset (State (Fin n))) (j : Fin (number n).n) :=
  D ⊆ A.close ((number n).e j)

omit [AddCommGroup G] in
theorem hasCenter {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) : ∃ j, centers A D j := by
  obtain ⟨x,h⟩ := h
  exact ⟨(number n).e.symm x,by simpa [centers]⟩

def center {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) := (number n).e (pick (hasCenter h))

omit [AddCommGroup G] in
theorem center_spec {n : ℕ} {A : Atlas n G} {D : Finset (State (Fin n))}
    (h : ∃ o, D ⊆ A.close o) : D ⊆ A.close (center h) := pick_spec (hasCenter h)

omit [AddCommGroup G] in
theorem centerCode (data : SP F (fun i ↦ (A i).input e))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i)))
    (ex : ∀ i, ∃ o, D i ⊆ (A i).close o) :
    SP F (fun i ↦ (number (n i)).key (center (ex i))) := by
  refine WalkLP.atKey (L := fun i ↦ number (n i)) (j := fun i ↦ pick (hasCenter (ex i))) ?_
  refine bits.len.selectIndex (R := fun i ↦ centers (A i) (D i)) (fun i ↦ hasCenter (ex i)) ?_
  intro K l j
  have row := (data.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j
  let T := Steps (fun i ↦ (number (n i)).n)
  refine (row.len.all (R := fun (i : T) k ↦ (number (n i.1)).e k ∈ D i.1 →
    (number (n i.1)).e k ∈ (A i.1).close ((number (n i.1)).e i.2)) ?_).iff ?_
  · intro _ u k
    exact ((readBit ((bits.pull l).pull u) (j := fun i ↦ i.2) k).neg.disj
      (readBit (D := fun i ↦ (A i.1.1).close ((number (n i.1.1)).e i.1.2)) (row.pull u) (j := fun i ↦ i.2) k)).iff fun _ ↦ imp_iff_not_or.symm
  intro i
  exact ⟨fun h v hv ↦ by
    obtain ⟨k,rfl⟩ := (number (n i.1)).e.surjective v
    exact h k hv,fun h _ hv ↦ h hv⟩

theorem paired (num : SP F (fun i ↦ .idx (n i)))
    (bits : SP F (fun i ↦ (number (n i)).bits (D i))) :
    SP F (fun i ↦ .bit (decide (Paired (D i)))) := by
  refine (num.any (R := fun i v ↦ (v,true) ∈ D i ∧ (v,false) ∈ D i) ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro _ l k
  exact (test (bits.pull l) k true).conj (test (bits.pull l) k false)

end Code

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
