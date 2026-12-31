import GeneralDeltaIP.OddProgress.Results
import GeneralDeltaIP.OddAdvance.Results
import GeneralDeltaIP.OddLookup.Results
import GeneralDeltaIP.ChartCode.Results

/-! # Computing the current rational chart and updating its pivot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

theorem advanceCode : AdvanceCode := advanceCode_of lookUp

theorem chartCode (keys : SP E (fun i ↦ indices (I i)))
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (v : ∀ i, valid (H i) (I i)) :
    SP E (fun i ↦ matrix (chart (H i) (I i))) := by
  have source : SP E (fun i ↦ .mat (overQ (H i))) := data
  have pivot : SP E (fun i ↦ .mat ((overQ (H i)).submatrix id (I i))) :=
    source.pickColumns keys
  exact (pivot.invertQ v).matrixMul source size

theorem searchCode : SearchCode := by
  intro Ω E r n I H D t index size data v cap
  induction t with
  | zero => exact index
  | succ t ih =>
    have ok (i) := (progress (H i) (I i) (v i) t).1
    exact advanceCode D ih (chartCode ih size data ok) (fun i ↦ values_ok _ _ (ok i) (cap i))

end GroupOptimization.GeneralDeltaIP.OddPivot
