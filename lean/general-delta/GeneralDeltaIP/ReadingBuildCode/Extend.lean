import GeneralDeltaIP.ReadingBuildCode.Usable
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Updating the left inverse from the first usable reading -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.BuildCode

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {a : ∀ i, State (m i) (N i)}
    {j : ∀ i, Fin (m i)} {e k : ∀ i, Fin (N i)}

private theorem product (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (inv : SP E (fun i ↦ .integerMatrix (a i).R)) :
    SP E (fun i ↦ .integerMatrix (A i * (a i).R)) := by
  have left : SP E (fun i ↦ .mat (overQ (A i))) := matrix
  have right : SP E (fun i ↦ .mat (overQ (a i).R)) := inv
  change SP E (fun i ↦ .mat (overQ (A i * (a i).R)))
  exact (left.matrixMul right matrix.len).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

private theorem updateCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (ar : SP E (fun i ↦ .integerMatrix (A i * (a i).R)))
    (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (update (A i) (a i) (j i) (e i) (k i))) := by
  have coeff := (matrix.get (i := e) row).entry col
  have val := (ar.get (i := e) row).entry key
  have delta : SP E (fun i ↦ .rat (if e i = k i then 1 else 0)) :=
    ((row.eqFin key).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ by split <;> rfl
  exact (coeff.mulQ (delta.subQ val)).congr fun i ↦ by simp [update]

private theorem entryCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (state : SP E (fun i ↦ (a i).input))
    (ar : SP E (fun i ↦ .integerMatrix (A i * (a i).R)))
    (col : SP E (fun i ↦ .idx (j i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat ((extend (A i) (a i)).R (j i) (k i))) := by
  have old := (state.snd.get (i := j) col).entry key
  simp only [extend, Matrix.of_apply, Int.cast_add, Int.cast_sum]
  refine old.addQ (matrix.len.sumQ fun D l row ↦ ?_)
  have use := firstCode (matrix.pull l) (state.fst.pull l) (col.pull l) row
  have value := updateCode (matrix.pull l) (ar.pull l) (col.pull l) row (key.pull l)
  refine (use.ite value (Run.zeroQ D)).congr fun i ↦ ?_
  split <;> simp only [Int.cast_zero]

theorem extendCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (state : SP E (fun i ↦ (a i).input)) :
    SP E (fun i ↦ (extend (A i) (a i)).input) := by
  have ar := product (a := a) matrix state.snd
  refine (reachedCode matrix state.fst).both (Q := fun _ _ ↦ True) ?_
  refine state.fst.len.vec fun _ l col ↦ (matrix.len.pull l).vector fun F r key ↦ ?_
  have pull := r.trans l
  exact entryCode (E := F) (a := fun i ↦ a i.1.1)
    (matrix.pull pull) (state.pull pull) (ar.pull pull) (col.pull r) key

end GroupOptimization.GeneralDeltaIP.Gain.Reading.BuildCode
