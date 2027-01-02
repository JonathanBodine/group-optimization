import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.AlignmentHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

theorem limitClusterClasses_aux_formula {u v : ℤ → ℤ} (index : ConsecutiveIndex u v) :
    (∀ i, u i = u 0 + 2*i ∧ v i = u 0 + 2*i + 1) ∨
    (∀ i, u i = u 0 - 2*i ∧ v i = u 0 - 2*i - 1) := by
  rcases index.2 with pos | neg
  · left
    intro i
    have eq := alignment_aux_constant (fun j ↦ u j - 2*j) (fun j ↦ by have := pos j; omega) i
    have := pos i
    omega
  right
  intro i
  have eq := alignment_aux_constant (fun j ↦ u j + 2*j) (fun j ↦ by have := neg j; omega) i
  have := neg i
  omega

end GroupOptimization.DeltaModularIP
end
