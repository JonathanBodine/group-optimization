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

/-- Equation (2.2) (Labeled box problem). A maximizing answer is an integral
point of the translate in the given intervals with label r, maximizing pᵀy
among exactly those points. -/
theorem labeledBoxProblem (L : RationalSpace (Fin n)) (B : Box n) (y : Fin n → ℤ) :
    B.Correct L (.optimal y) ↔
      let feasible := fun z : Fin n → ℤ ↦
        (fun i ↦ (z i : ℚ) - B.y₀.val i) ∈ L ∧ IP.Within B.lower B.upper z ∧
          ∑ i, z i • B.labels.γ i = B.labels.r
      feasible y ∧ ∀ z, feasible z → B.profit ⬝ᵥ z ≤ B.profit ⬝ᵥ y := by
  rfl

end GroupOptimization.DeltaModularIP
end
