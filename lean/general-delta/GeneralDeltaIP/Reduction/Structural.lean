import GeneralDeltaChallenges.Reduction
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Program.Basic
import GeneralDeltaIP.Regularity.Distance

/-! # From structural approximation and promised optimization to the challenge

This is the short route through c9bda9ed600fb6d0 and 9e0a563e0a7abc2f(2).
The two hypotheses below are independent formalization targets.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation

variable {D a : ℕ}

/-- Full determinants of A give a normalized cap bound for the rational
kernel, even when the original columns generate a nonprimitive lattice. -/
theorem Instance.Promised.kernel (I : Instance) (h : I.Promised D) :
    Cap.AtMost I.kernel D :=
  Cap.atMost_ker I.A h.1 h.2

/-- Make the uniformity and the order of all witness quantifiers explicit. -/
theorem boundedDistanceAt_iff_comparison :
    BoundedDistanceAt D ↔
      ∃ a : ℕ, ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D →
        ∃ (r : ℕ) (T : Matrix (Fin r) ι ℤ), T.IsTotallyUnimodular ∧
          distance (modTwo L) (Binary.rowSpace T) ≤ a := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun L hL ↦ ?_⟩
    obtain ⟨_,⟨r,T,hT,rfl⟩,hd⟩ := regularDistance_le_iff.mp (h L hL)
    exact ⟨r,T,hT,hd⟩
  rintro ⟨a,h⟩
  refine ⟨a,fun L hL ↦ ?_⟩
  obtain ⟨r,T,hT,hd⟩ := h L hL
  exact regularDistance_le_iff.mpr ⟨_,⟨r,T,hT,rfl⟩,hd⟩

theorem DistanceSolverAt.solve (solve : DistanceSolverAt D a)
    (bound : ∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a) : SolvableAt D :=
  SolvesOn.restrict solve (fun I h ↦ ⟨h,bound I h⟩)

/-- Fix the distance threshold before choosing a program for this D. -/
theorem solvableAt_of_boundedDistance (structureThm : BoundedDistanceAt D)
    (optimize : ∀ k, DistanceSolverAt D k) : SolvableAt D := by
  obtain ⟨k,hk⟩ := structureThm
  exact (optimize k).solve fun I hI ↦ hk _ (hI.kernel I)

/-- No constructive procedure for the structural comparison is used here. -/
theorem generalDelta_of_boundedDistance (structureThm : BoundedDistance)
    (optimize : DistanceSolver) : GeneralDelta :=
  fun D hD ↦ solvableAt_of_boundedDistance (structureThm D hD) (optimize D hD)

end GroupOptimization.GeneralDeltaIP
