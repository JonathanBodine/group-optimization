import GeneralDeltaChallenges.StarCode
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.Minimization.BatchProgram

/-! # Testing membership in the rational row span by one extra row -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

private def appendRow {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℚ) (y : Fin n → ℚ) :
    Matrix (Fin (r+1)) (Fin n) ℚ :=
  Matrix.of (Fin.append A.row (fun _ : Fin 1 ↦ y))

private theorem rank_test {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℚ) (y : Fin n → ℚ) :
    A.rank = (appendRow A y).rank ↔ y ∈ Submodule.span ℚ (Set.range A.row) := by
  let B := appendRow A y
  have left (j : Fin r) : B.row (j.castAdd 1) = A.row j :=
    Fin.append_left A.row (fun _ : Fin 1 ↦ y) j
  have right (j : Fin 1) : B.row (j.natAdd r) = y :=
    Fin.append_right A.row (fun _ : Fin 1 ↦ y) j
  have sub : Submodule.span ℚ (Set.range A.row) ≤ Submodule.span ℚ (Set.range B.row) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_,left j⟩
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  constructor
  · intro rank
    rw [Submodule.eq_of_le_of_finrank_eq sub rank]
    exact Submodule.subset_span ⟨_,right 0⟩
  intro hy
  refine congrArg (fun U : Submodule ℚ (Fin n → ℚ) ↦ Module.finrank ℚ U)
    (le_antisymm sub (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  cases j using Fin.addCases with
  | left j => exact Submodule.subset_span ⟨j,(left j).symm⟩
  | right j => rw [right]; exact hy

theorem inRowsCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} {y : ∀ i, Fin (n i) → ℚ}
    (data : SP E (fun i ↦ .mat (A i))) (test : SP E (fun i ↦ .rats (y i))) :
    SP E (fun i ↦ .bit (decide (y i ∈ Submodule.span ℚ (Set.range (A i).row)))) := by
  have last : SP E (fun i ↦ .vec 1 fun _ ↦ .rats (y i)) :=
    (Run.one E).vec fun _ l _ ↦ test.pull l
  have aug : SP E (fun i ↦ .mat (appendRow (A i) (y i))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ℚ) (encode := fun _ ↦ Value.rats)
      (x := fun i ↦ (A i).row) (y := fun i (_ : Fin 1) ↦ y i) data last
  exact (data.matrixRank.eq aug.matrixRank).iff fun i ↦ rank_test (A i) (y i)

end GroupOptimization.GeneralDeltaIP.StarCode
