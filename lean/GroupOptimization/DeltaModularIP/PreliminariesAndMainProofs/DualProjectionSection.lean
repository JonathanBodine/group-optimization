import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

/-!
# Preliminaries, the three tools and proofs of the main theorems (Sections 2–4)

Theorems 1.1–1.3 and A–C have separate statements. The coordinate sets in the mathematical
assertions may have any finite labeling. For algorithms they are numbered from zero.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## Preliminaries -/

/-- Equation (2.1) (Duality of projection and section). Orthogonal complementation
exchanges projection and section on the same set of surviving coordinates. -/
theorem dualProjectionSection (L : Submodule K (E → K)) (S : Set E) :
    dual (proj L S) = sect (dual L) S ∧ dual (sect L S) = proj (dual L) S := by
  exact ⟨Binary.dual_project L S, Binary.dual_sectionSpace L S⟩

end GroupOptimization.DeltaModularIP
end
