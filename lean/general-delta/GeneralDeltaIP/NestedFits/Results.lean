import GeneralDeltaChallenges.ClassStep

/-!
# Restricting twice in a family of equation spaces

The increasing enumeration of a subfamily of retained columns
composes with the first enumeration. Matching the enumerations
exactly avoids any relabeling assumption on the family.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

variable {P : Family} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem fits_enumeration (F : Finset (Fin N)) {k : ℕ} (hk : F.card = k) :
    Fits P (T.submatrix id (F.orderEmbOfFin hk)) ↔ Fits P (restrictCols F T) := by
  subst k
  rfl

theorem fits_nested (F : Finset (Fin N)) (Y : Finset (Fin F.card)) :
    Fits P (restrictCols Y (restrictCols F T)) ↔
      Fits P (restrictCols (Y.image (F.orderEmbOfFin rfl)) T) := by
  have card := card_image_of_injective Y (F.orderEmbOfFin rfl).injective
  have order : (Y.orderEmbOfFin rfl).trans (F.orderEmbOfFin rfl) =
      (Y.image (F.orderEmbOfFin rfl)).orderEmbOfFin card :=
    orderEmbOfFin_unique' card fun i ↦ mem_image_of_mem _ (Y.orderEmbOfFin_mem rfl i)
  rw [← fits_enumeration _ card, ← order]
  rfl

theorem fits_sdiff (F : Finset (Fin N)) (S : Finset (Fin F.card)) :
    Fits P (restrictCols (univ \ S) (restrictCols F T)) ↔
      Fits P (restrictCols (F \ S.image (F.orderEmbOfFin rfl)) T) := by
  rw [fits_nested, image_sdiff _ _ (F.orderEmbOfFin rfl).injective,
    image_orderEmbOfFin_univ]

end GroupOptimization.GeneralDeltaIP.Gain
