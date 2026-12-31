import GeneralDeltaChallenges.SignedPairs

/-! # Switching an entire partition of balanced pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

def Allowed (L : Set (Dart V)) (x : V → ℤ) : Prop :=
  mass x ≤ 2 ∧ (mass x = 2 → ∃ e ∈ L, e.val = x)

def SwitchPieces : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I]
    (L : Set (Dart V)), (lift L).Pack univ s →
    ∀ w : I → V → ℤ, (∀ i, Allowed L (w i)) → ∑ i, w i = 0 → Limited w c →
      ∃ η : V → ℤ, Signs η ∧ ∑ i, |η ⬝ᵥ w i| ≤ (k : ℤ)

def SwitchReduction : Prop := BalancedDeletion → SwitchPieces

end GroupOptimization.GeneralDeltaIP.Flow
