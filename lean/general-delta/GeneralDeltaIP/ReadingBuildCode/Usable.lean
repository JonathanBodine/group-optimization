import GeneralDeltaChallenges.ReadingBuild
import GroupOptimization.Minimization.Masks
import GeneralDeltaIP.WalkCode.Matrix

/-! # Testing which rows can determine another coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.BuildCode

open Finset Matrix GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {S : ∀ i, Finset (Fin (m i))} {j : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

private theorem nonzero {x : ∀ i, Fin (m i) → ℤ}
    (vec : SP E (fun i ↦ .integerVector (x i))) (index : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (x i (j i) ≠ 0))) :=
  ((vec.entry index).eqQ (Run.zeroQ E)).neg.iff fun _ ↦ by simp

theorem usableCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (usable (A i) (S i) (j i) (e i)))) := by
  have vec := matrix.get (i := e) row
  have others := mask.len.all (R := fun i k ↦ k ≠ j i → A i (e i) k ≠ 0 → k ∈ S i) ?_
  · exact (((mask.mem col).neg).conj ((nonzero vec col).conj others)).iff fun _ ↦ Iff.rfl
  intro _ l k
  exact (k.eqFin (col.pull l)).neg.imp ((nonzero (vec.pull l) k).imp ((mask.pull l).mem k))

theorem firstCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (first (A i) (S i) (j i) (e i)))) := by
  have before := matrix.len.all (R := fun i f ↦ usable (A i) (S i) (j i) f → e i ≤ f) ?_
  · exact ((usableCode matrix mask col row).conj before).iff fun _ ↦ Iff.rfl
  intro _ l f
  exact (usableCode (matrix.pull l) (mask.pull l) (col.pull l) f).imp
    (((row.pull l).le f).iff fun _ ↦ Iff.rfl)

theorem reachedCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (reached (A i) (S i))) := by
  refine mask.len.mask fun _ l col ↦ ?_
  have new := (matrix.len.pull l).any (R := fun i e ↦ usable (A i.1) (S i.1) i.2 e) ?_
  · exact (((mask.pull l).mem col).disj new).iff fun _ ↦ by simp [reached]
  exact fun _ r row ↦ usableCode (matrix.pull (r.trans l)) (mask.pull (r.trans l)) (col.pull r) row

end GroupOptimization.GeneralDeltaIP.Gain.Reading.BuildCode
