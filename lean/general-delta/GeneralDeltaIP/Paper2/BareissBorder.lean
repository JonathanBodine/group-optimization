import GeneralDeltaChallenges.Paper2BareissBorder

/-! # Laplace expansion and the signed real kernel generator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix Module

variable {m : ℕ} (M : Matrix (Fin m) (Fin (m+1)) ℝ)

theorem expand (u : Fin (m+1) → ℝ) : (border M u).det = u ⬝ᵥ cofactors M := by
  rw [det_succ_row _ (Fin.last m), dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e : (border M u).submatrix (Fin.last m).succAbove j.succAbove =
      M.submatrix id j.succAbove := by
    ext i k
    simp [border]
  rw [e]
  simp only [Fin.val_last, border, Matrix.of_apply, Fin.snoc_last, cofactors,
    mul_left_comm, mul_comm]

theorem nullVector : M *ᵥ cofactors M = 0 := by
  ext i
  change M.row i ⬝ᵥ cofactors M = 0
  rw [← expand]
  refine Matrix.det_zero_of_row_eq (i.castSucc_ne_last) ?_
  funext j
  simp [border]

theorem nonzero (hr : M.rank = m) : cofactors M ≠ 0 := by
  have li : LinearIndependent ℝ M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact (M.rank_eq_finrank_span_row.symm.trans hr).symm
  obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank li (by simp)
  have unit : IsUnit (border M u) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hu
  have nz := ((isUnit_iff_isUnit_det _).mp unit).ne_zero
  intro h
  rw [expand, h, dotProduct_zero] at nz
  exact nz rfl

theorem span_kernel (hr : M.rank = m) :
    LinearMap.ker (toLin' M) = Submodule.span ℝ {cofactors M} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (LinearMap.mem_ker.mpr (nullVector M)))
  · rw [finrank_span_singleton (nonzero M hr)]
    have dim := (toLin' M).finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at dim
    change M.rank + _ = _ at dim
    omega

theorem ternary (htu : M.IsTotallyUnimodular) (j : Fin (m+1)) :
    cofactors M j = 0 ∨ cofactors M j = 1 ∨ cofactors M j = -1 := by
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff M).mp htu m id j.succAbove
  rw [cofactors, ← hs]
  rcases neg_one_pow_eq_or ℝ (m+j.val) with h | h <;>
    cases s <;> simp [h]

theorem bordering : Bordering := by
  intro m M
  refine ⟨?_,expand M,nullVector M,fun hr ↦ ⟨span_kernel M hr,nonzero M hr,ternary M⟩⟩
  rintro rfl
  ext j
  simp [cofactors]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
