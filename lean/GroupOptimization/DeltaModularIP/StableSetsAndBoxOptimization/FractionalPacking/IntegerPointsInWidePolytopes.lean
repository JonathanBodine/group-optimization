import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.IntegerPointsInWidePolytopesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-- Lemma 17.4 (Integer points in wide rational polytopes). A rational polytope
of width at least (4ᵏ − 1)/3 contains an integer point. Even for k = 0, when the
threshold is zero, `WidthAtLeast` excludes the empty hull. -/
theorem integerPointsInWidePolytopes {k : ℕ} (P : Finset (Fin k → ℚ))
    (hw : WidthAtLeast (convexHull ℝ (ratVec ℝ '' (P : Set (Fin k → ℚ)))) (((4 : ℝ)^k - 1) / 3)) :
    ∃ z : Fin k → ℤ, intVec ℝ z ∈ convexHull ℝ (ratVec ℝ '' (P : Set (Fin k → ℚ))) := by
  have hne : P.Nonempty :=
    Finset.coe_nonempty.mp (Set.image_nonempty.mp (convexHull_nonempty_iff.mp hw.1))
  have fin := P.finite_toSet.image (ratVec ℝ)
  have ne := (Finset.coe_nonempty.mpr hne).image (ratVec ℝ)
  apply Shared.integerPointsInWidePolytopes_aux_Proof.integerPointsInWidePolytopes_aux_elementaryFlat
    k _ fin ne _ (integerPointsInWidePolytopes_aux_wide fin ne hw.2)
  rintro _ ⟨x, _, rfl⟩ i
  exact ⟨x i, rfl⟩

end GroupOptimization.DeltaModularIP.StableBox
end
