import GeneralDeltaChallenges.GroundModel
import GeneralDeltaIP.Replication.Spectrum

/-! # A restriction inside a restricted set of columns

Reading the selected columns in two stages or by their image in the
original set gives the same normalized cap. The two lists of indices
have the same range, and the direct list has no repetitions.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Replication

theorem fits_image {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}
    (B : Finset (Fin F.card)) :
    Fits TUFamily (restrictCols B (restrictCols F T)) ↔
      Fits TUFamily (restrictCols (B.image (F.orderEmbOfFin rfl)) T) := by
  let f := F.orderEmbOfFin rfl
  let E := B.image f
  let e := E.orderEmbOfFin rfl
  have mem (j) : f (B.orderEmbOfFin rfl j) ∈ Set.range e := by
    rw [show Set.range e = (E : Set (Fin N)) from range_orderEmbOfFin _ _]
    exact mem_image_of_mem _ (B.orderEmbOfFin_mem rfl j)
  choose π eq using mem
  have onto : Function.Surjective π := by
    intro i
    obtain ⟨b, hb, he⟩ := mem_image.mp (E.orderEmbOfFin_mem rfl i)
    have inB : b ∈ Set.range (B.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hb
    obtain ⟨j, rfl⟩ := inB
    exact ⟨j, e.injective ((eq j).trans he)⟩
  have same : restrictCols B (restrictCols F T) = (restrictCols E T).submatrix id π := by
    ext i j
    exact congrArg (T i) (eq j).symm
  have span : Cap.rowSpace ((restrictCols E T).submatrix id π) =
      copies (Cap.rowSpace (restrictCols E T)) π := span_read _ _
  rw [same, Fits, Fits, TUFamily, TUFamily, span, rho_copies onto]

end GroupOptimization.GeneralDeltaIP.Gain
