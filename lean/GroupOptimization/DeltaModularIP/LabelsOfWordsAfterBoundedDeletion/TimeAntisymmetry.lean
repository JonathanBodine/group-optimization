import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

omit [Fintype V] in
/-- Equation (K.1) (Antisymmetry of the times). For every potential, the first time
at the mate is minus the second time. -/
theorem timeAntisymmetry (θ : Node V → ℝ) :
    ∀ x : State V, tMinus θ (mate x) = -tPlus θ x := by
  intro x
  simp [tMinus, tPlus, θbar, Node.φ, mate]
  ring

end
end GroupOptimization.DeltaModularIP.Words
end
