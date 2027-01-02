import GroupOptimization.DeltaModularIP.Shared.Mates.Order
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.37 (Higman's lemma). In an infinite sequence of finite words over a
finite alphabet, an earlier word occurs as a subsequence of a later one. The order
embedding selects its letter positions. -/
theorem higmansLemma {𝒜 : Type} [Fintype 𝒜] (n : ℕ → ℕ) (w : ∀ i, Fin (n i) → 𝒜) :
    ∃ a b, a < b ∧ ∃ e : Fin (n a) ↪o Fin (n b), ∀ j, w a j = w b (e j) := by
  exact Shared.Mates.words n w

end GroupOptimization.DeltaModularIP
end
