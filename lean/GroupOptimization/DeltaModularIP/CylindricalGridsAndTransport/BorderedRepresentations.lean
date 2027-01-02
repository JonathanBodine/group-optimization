import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.AdmissiblePaths
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.UndefinedProposalsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-! ## Graphic amalgams across a disk -/

/-- Theorem 9.1 (Bordered representations). Bounded input and output borders
with nonzero response on every nonsingular block bound the path-width. -/
theorem borderedRepresentations (h : ℕ) (hh : 1 ≤ h) : ∃ w, BorderedBound h w := by
  obtain ⟨r,bound⟩ := UniqueMinor.siteBound h hh
  by_contra bad
  have wide (w : ℕ) : ∃ (R C S T : Type) (_ : Fintype R) (_ : Fintype C)
      (_ : Fintype S) (_ : Fintype T) (B : UniqueMinor.ChartData R C S T),
      UniqueMinor.BorderedChart h B ∧ w < UniqueMinor.pathWidth (UniqueMinor.identityRowSpace B.A) := by
    by_contra fail
    refine bad ⟨w,?_⟩
    intro R C I J _ _ _ _ A Yin Yout hi hj hb
    rw [display,Submodule.comap_top,top_inf_eq]
    refine le_of_not_gt fun gt ↦ fail ⟨R,C,I,J,‹Fintype R›,‹Fintype C›,‹Fintype I›,
      ‹Fintype J›,⟨A,Yin,Yout⟩,⟨hi,hj,hb⟩,?_⟩
    simp only [UniqueMinor.pathWidth,conn_eq]
    exact gt
  obtain ⟨S,T,_,_,P,good⟩ := admissiblePaths h wide (r+3) (by omega)
  have := bound P good
  omega

end GroupOptimization.DeltaModularIP.Disk
end
