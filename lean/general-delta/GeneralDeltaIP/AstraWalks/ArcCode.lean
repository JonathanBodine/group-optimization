import GeneralDeltaIP.AstraWalks.Reachable

/-! # Computing the prefix graph and extension oracle -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


namespace Code

open GroupSFM GroupSFM.Machine Stable

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}

variable {w : Ω → ℕ} {S T : ∀ i, Finset (Fin (J i).n)}
    {v : ∀ i, Fin (J i).n}

theorem boundaryCode (d : SP E (fun i ↦ (J i).data))
    (b : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (boundary (J i).graph (S i))) := by
  refine d.snd.len.mask fun _ l j ↦ ?_
  have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
  exact (equiv ((b.pull l).mem e.fst.fst) ((b.pull l).mem e.snd.fst)).neg.iff
    fun _ ↦ by simp [boundary]

def listCode (J : Job) (w : ℕ) := Value.list Value.mask (options J.graph w)

theorem arcCode (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (a : SP E (fun i ↦ listCode (J i) (w i))) :
    SP E (fun i ↦ encode (.fin (options (J i).graph (w i)).length)
      (arc (J i).graph (w i))) := by
  unfold listCode at a
  refine a.len.vec fun _ l j ↦ (a.len.pull l).vec fun H r k ↦ ?_
  have x := ((a.pull l).listGet (i := fun i ↦ i.2) j).pull r
  have y := (a.pull (r.trans l)).listGet (i := fun i ↦ i.2) k
  have b := (boundaryCode (d.pull (r.trans l)) y).card.le (p.pull (r.trans l))
  exact ((x.subset y).conj ((y.card.eq (x.card.add (Run.const H 1))).conj b)).iff fun _ ↦ Iff.rfl

theorem eqMask {n : Ω → ℕ} {S T : ∀ i, Finset (Fin (n i))} (a : SP E (fun i ↦ .mask (S i))) (b : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ .bit (decide (S i = T i))) :=
  ((a.subset b).conj (b.subset a)).iff fun _ ↦ le_antisymm_iff.symm

theorem liveCode (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (a : SP E (fun i ↦ listCode (J i) (w i)))
    (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (live (J i).graph (w i) (S i)))) := by
  let A i := options (J i).graph (w i)
  let P i j k := (A i).get j = S i ∧ (A i).get k = univ ∧
    ReflTransGen (arc (J i).graph (w i)) j k
  have g := arcCode d p a
  unfold listCode at a
  refine (a.len.any (R := fun i j ↦ ∃ k, P i j k) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  refine ((a.len.pull l).any (R := fun i k ↦ P i.1 i.2 k) ?_).iff fun _ ↦ Iff.rfl
  intro D r k
  have x := ((a.pull l).listGet (i := fun i ↦ i.2) j).pull r
  have y := (a.pull (r.trans l)).listGet (i := fun i ↦ i.2) k
  have u := reach (E := D) (u := fun i ↦ i.1.2) (v := fun i ↦ i.2)
    (g.pull (r.trans l)) (j.pull r) k
  exact ((eqMask x (s.pull (r.trans l))).conj
    ((eqMask y y.len.univ).conj u)).iff fun _ ↦ Iff.rfl

theorem availableCode (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (a : SP E (fun i ↦ listCode (J i) (w i)))
    (s : SP E (fun i ↦ .mask (S i))) (x : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (available (J i).graph (w i) (S i) (v i)))) := by
  have b := s.insert x
  exact ((s.mem x).neg.conj (((boundaryCode d b).card.le p).conj
    (liveCode d p a b))).iff fun _ ↦ Iff.rfl

theorem advanceCode (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (a : SP E (fun i ↦ listCode (J i) (w i)))
    (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (advance (J i).graph (w i) (S i))) := by
  refine d.fst.mask fun _ l j ↦ ?_
  have h := availableCode (d.pull l) (p.pull l) (a.pull l) (s.pull l) j
  have u := (d.fst.pull l).all (R := fun i y ↦
    available (J i.1).graph (w i.1) (S i.1) y → y ≤ i.2) (by
      intro H r k
      have e := availableCode (d.pull (r.trans l)) (p.pull (r.trans l)) (a.pull (r.trans l))
        (s.pull (r.trans l)) k
      exact (e.imp (k.le (j.pull r))).iff fun _ ↦ Iff.rfl)
  exact (((s.pull l).mem j).disj (h.conj u)).iff fun _ ↦ by simp [advance]

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

