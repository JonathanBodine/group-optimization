import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-- Lemma 2.2 (Regular spaces). Regularity is closed under duality, projection
and section. Distance to regularity is invariant under duality, cannot increase
under either coordinate operation, and changes by at most the distance moved. -/
theorem regularSpaces (V V' : BinarySpace E) (S : Set E) :
    (Regular V → Regular (dual V) ∧ Regular (proj V S) ∧ Regular (sect V S)) ∧
    dreg (dual V) = dreg V ∧ dreg (proj V S) ≤ dreg V ∧ dreg (sect V S) ≤ dreg V ∧
    |(dreg V : ℤ) - dreg V'| ≤ (dist V V' : ℤ) := by
  refine ⟨fun h ↦ ⟨Binary.Regular.dual h, Binary.Regular.project h S,
      Binary.Regular.sectionSpace h S⟩, Binary.regularDistance_dual V,
    Binary.regularDistance_project_le V S, Binary.regularDistance_sectionSpace_le V S, ?_⟩
  rw [abs_le, dreg_eq, dreg_eq, dist_eq]
  have h := Binary.regularDistance_triangle V' V
  rw [Binary.distance_comm V' V] at h
  have := Binary.regularDistance_triangle V V'
  omega

end GroupOptimization.DeltaModularIP
end
