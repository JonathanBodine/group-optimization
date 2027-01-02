import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundarySystems

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

/-- Equation (D.7), Error bound at a linked boundary. With p = max(3,⌈m₀/4⌉),
take the maximum of the apex, annular and small-interface bounds. -/
theorem linkedBoundaryError (k : ℕ) (B : TestBounds k) :
    B.bL = max (max (B.b₁ (B.c₃ + 1)) (B.b₂ B.c')) (4 * B.p) := by
  rfl

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
