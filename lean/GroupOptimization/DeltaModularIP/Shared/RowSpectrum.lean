import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions

/-! # Row spaces and normalized spectra under terminal substitution -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.RowSpectrum

open Matrix Module Approx Shared GroupConstrainedIP
open scoped Classical

variable {E F I R S : Type} [Fintype I]

theorem stackRows (M : Matrix R E ℤ) (N : Matrix S E ℤ) :
    row (M.fromRows N) = row M ⊔ row N := by
  have range : Set.range (overQ (M.fromRows N)).row =
      Set.range (overQ M).row ∪ Set.range (overQ N).row := by
    ext x
    constructor
    · rintro ⟨i|j,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
  rw [row, range, Submodule.span_union]
  rfl

theorem mapRows (A : Matrix I E ℤ)
    (N : Matrix R F ℤ) (g : I → F) :
    (row N).map ((overQ A).vecMulLinear.comp (read ℚ g)) =
      row (N.submatrix id g * A) := by
  rw [row, Submodule.map_span, ← Set.range_comp, row]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext i j
  exact ((Int.castRingHom ℚ).map_vecMul A ((N.submatrix id g).row i) j).symm

theorem minorMagnitudes [DecidableEq I] (A : Matrix I E ℤ) :
    Schur.magnitudes (overQ A) = Nat.cast '' maximalMinors A := by
  have absDet (f : I → E) : |((overQ A).submatrix id f).det| =
      ((A.submatrix id f).det.natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_det]
    rfl
  ext d
  constructor
  · rintro ⟨nz, f, rfl⟩
    rw [absDet] at nz ⊢
    exact ⟨_, ⟨Nat.cast_ne_zero.mp nz, f, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨nz, f, rfl⟩, rfl⟩
    exact ⟨Nat.cast_ne_zero.mpr nz, f, absDet f⟩

/-- Equality in Lemma 10.7 is for raw minors. Clearing the two presentations
and comparing contents gives equality of the normalized spectra as well. -/
theorem sameSpectrum [Fintype E] [Fintype F]
    [DecidableEq I] [Fintype R] [DecidableEq R] (M : Matrix I E ℤ) (N : Matrix R F ℤ)
    (ind : LinearIndependent ℚ (overQ M).row) (same : maximalMinors M = maximalMinors N) :
    spectrum (row M) = spectrum (row N) := by
  have eq : Schur.magnitudes (overQ M) = Schur.magnitudes (overQ N) := by
    rw [minorMagnitudes, minorMagnitudes, same]
  obtain ⟨f,hf⟩ := (MinorBounds.independent_iff_square (overQ M)ᵀ).mp ind
  rw [← transpose_submatrix, det_transpose] at hf
  exact Display.spectrum_eq eq ⟨_, abs_ne_zero.mpr hf, f, rfl⟩

end GroupOptimization.DeltaModularIP.RowSpectrum
