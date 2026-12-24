import TrimodularIP.Reduction.Rank

/-! # The rank-order minor example in the introduction, lines 103–104 -/

namespace GroupOptimization.TrimodularIP.Introduction

open Matrix IP Polyhedra Circuits

def family (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, N; 0, 3]

/-- The full determinant attains the promised bound for every parameter. -/
theorem family_trimodular (N : ℤ) :
    (overQ (family N)).rank = 2 ∧ RankMinors (family N) 3 ∧ (family N).det = 3 := by
  have hr : (overQ (family N)).rank = 2 := by
    have hu : IsUnit (overQ (family N)).det := by
      rw [isUnit_iff_ne_zero]
      norm_num [overQ, family, det_fin_two]
    rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hu), Fintype.card_fin]
  refine ⟨hr, Short.rank_minors (Short.full_of_rank hr) ?_, by norm_num [family, det_fin_two]⟩
  intro f
  simp only [orderedDet, det_fin_two, submatrix_apply, id_eq]
  generalize f 0 = i
  generalize f 1 = j
  fin_cases i <;> fin_cases j <;> norm_num [family]

/-- No uniform bound on even the one-by-one minors follows. -/
theorem unbounded_minor (B : ℕ) :
    ∃ N : ℤ, RankMinors (family N) 3 ∧
      B < ((family N).submatrix (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1)).det.natAbs ∧
      ¬ AllMinors (family N) B := by
  let N : ℤ := ↑(B + 1)
  have h : B < ((family N).submatrix (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1)).det.natAbs := by
    simp [family, N]
    omega
  exact ⟨N, (family_trimodular N).2.1, h, fun hb ↦
    h.not_ge (hb 1 (fun _ ↦ 0) (fun _ ↦ 1))⟩

end GroupOptimization.TrimodularIP.Introduction
