import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Proposition 6.1 (Sums). Direct sum, parallel extension, 2-gluing at non-loops
and triangle gluing preserve regularity. The disjoint union tags the two ground sets. -/
theorem regularSums {X : Type} [Fintype X] (V₁ : BinarySpace E) (V₂ : BinarySpace X)
    (h₁ : Regular V₁) (h₂ : Regular V₂) :
    Regular (directSum V₁ V₂) ∧ (∀ f, Regular (parallelExtension V₁ f)) ∧
    (∀ s s', Nonloop V₁ s → Nonloop V₂ s' →
      Regular (glue V₁ V₂ (fun _ : Unit ↦ s) (fun _ ↦ s'))) ∧
    (∀ S S', Triangle V₁ S → Triangle V₂ S' → Regular (glue V₁ V₂ S S')) := by
  exact ⟨Binary.Regular.directSum h₁ h₂, Binary.Regular.parallelExtension h₁,
    fun s s' ↦ Binary.edgeGluing V₁ V₂ s s' h₁ h₂,
    fun S S' ↦ Binary.triangleGluing V₁ V₂ S S' h₁ h₂⟩

end GroupOptimization.DeltaModularIP
end
