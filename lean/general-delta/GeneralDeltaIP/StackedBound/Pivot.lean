import GeneralDeltaChallenges.Complement
import GeneralDeltaIP.ComparisonGains.Minors

/-! # Transporting the chart pivot to the stacked equations -/

namespace GroupOptimization.GeneralDeltaIP.Gain.StackedBound

open Matrix Cap

variable {N h q r a : ℕ} {K : Matrix (Fin q) (Fin N) ℤ}
    {I : Fin q → Fin N}

theorem chart_presents (ha : 0 < a) (hp : K.submatrix id I = (a : ℤ) • 1) :
    Presents K (rowSpace K) ∧ magnitude K I ≠ 0 := by
  have hn : (K.submatrix id I).det ≠ 0 := by
    rw [hp, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast ha.ne')
  refine ⟨⟨?_, rfl⟩, Int.natAbs_ne_zero.mpr hn⟩
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ K)ᵀ).mpr
  refine ⟨I, ?_⟩
  rw [← transpose_submatrix, det_transpose]
  change (((K.submatrix id I).map fun z ↦ (z : ℚ)).det) ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hn

/-- Two bases of the same row space have the same nonzero normalized
coordinates. In particular the chart pivot survives the change of basis. -/
theorem pivot_ne {A : Matrix (Fin q) (Fin N) ℤ} (ha : Presents A (rowSpace K))
    (hk : Presents K (rowSpace K)) (hi : magnitude K I ≠ 0) :
    (A.submatrix id I).det ≠ 0 := by
  have hn := (normalized_ne_zero_iff K I).mpr hi
  rw [hk.normalized_eq ha] at hn
  exact Int.natAbs_ne_zero.mp ((normalized_ne_zero_iff A I).mp hn)

variable (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

theorem reindex : (stack T W).submatrix finSumFinEquiv id = fromRows T W := by
  ext (i | i) j <;> simp [stack]
  · exact congrFun (Fin.append_left T W i) j
  · exact congrFun (Fin.append_right T W i) j

theorem span_of_stack :
    Display.space ((fromRows T W).map (Int.castRingHom ℚ)) = rowSpace (stack T W) := by
  rw [← reindex, Display.space, rowSpace]
  change Submodule.span ℚ (Set.range
    (((stack T W).map (Int.castRingHom ℚ)).row ∘ finSumFinEquiv)) = _
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem pivot_det (J : Fin (h + r) → Fin N) :
    ((fromRows T W).submatrix id (J ∘ finSumFinEquiv)).det =
      ((stack T W).submatrix id J).det := by
  rw [← reindex]
  exact det_submatrix_equiv_self finSumFinEquiv ((stack T W).submatrix id J)

end GroupOptimization.GeneralDeltaIP.Gain.StackedBound
