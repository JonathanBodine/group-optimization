import GeneralDeltaChallenges.StarTest
import GeneralDeltaIP.StarSpan.InRows

/-! # Row span programs for signed equality and projection -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Matrix Binary GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ} {Y : ∀ i, Set (Fin (N i))}
    {e f : ∀ i, Fin (N i)} {x : ∀ i, Fin (N i) → ℚ}

private theorem clipCode (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (arg : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats (clip (Y i) (x i))) := by
  refine arg.len.vector fun F l j ↦ ?_
  have hit := (mask.pull l).mem (i := fun i ↦ i.2) j
  exact (hit.ite ((arg.pull l).entry j) (Run.zeroQ F)).congr fun i ↦ by
    by_cases h : i.2 ∈ Y i.1 <;> simp [clip,h]

theorem testCode (ht : TestSpan) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val))
    (b : Bool) : SP E (fun i ↦ .bit (decide (test (H i) (Y i) (e i) (f i) b))) := by
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data
  have rows : SP E (fun i ↦ .mat (cutCols (Y i) (H i))) := by
    refine mask.len.vec fun _ l j ↦ ?_
    have hit := (mask.pull l).mem (i := fun i ↦ i.2) j
    refine (src.len.pull l).vector fun F k t ↦ ?_
    have val := ((src.pull (k.trans l)).line t).entry (j.pull k)
    refine ((hit.pull k).ite val (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases h : i.1.2 ∈ Y i.1.1 <;> simp [cutCols,h]
  have vec : SP E (fun i ↦ .rats (checkVec (H i) (e i) (f i) b)) := by
    refine src.len.vector fun _ l j ↦ ?_
    have row := (src.pull l).line j
    have a := row.entry (left.pull l)
    have c := row.entry (right.pull l)
    cases b
    · exact a.subQ c
    exact a.subQ c.negQ
  exact (inRowsCode rows vec).iff fun i ↦ (ht (H i) (Y i) (e i) (f i) b).symm

theorem projectionCode (hp : CheckProjection) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset)) (arg : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .bit (decide (restrictCoords ℚ (Y i) (x i) ∈
      project (Cap.rowSpace (H i)) (Y i)))) := by
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data
  have rows : SP E (fun i ↦ .mat (cutRows (Y i) (H i))) := by
    refine src.len.vec fun _ l j ↦ ?_
    exact clipCode (mask.pull l) ((src.pull l).line j)
  exact (inRowsCode rows (clipCode mask arg)).iff fun i ↦ (hp (H i) (Y i) (x i)).symm

end GroupOptimization.GeneralDeltaIP.StarCode
