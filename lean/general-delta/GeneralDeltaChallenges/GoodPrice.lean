import GeneralDeltaChallenges.StableValue

/-! # A strict price gap forces a shortlist to capture the target -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

def goodPrice {V : Type} [Fintype V] (G : Graph V) (A : Finset V)
    (v : V → ℤ) (Y : Finset V) : Prop :=
  ∃ y, Relax.Feasible G A y ∧
    (3 : ℚ) * (alpha G A v : ℚ) < 2 * Relax.profit v y + ((∑ i ∈ Y, v i : ℤ) : ℚ)

def GoodCapture : Prop :=
  ∀ {V : Type} [Fintype V] {m : ℕ} (G : Graph V) (A : Finset V)
    (v : V → ℤ) (Y : Finset V), Y ⊆ A → Independent G Y → goodPrice G A v Y →
    ∀ x, Relax.Optimal G A v x → Relax.CoreFacts G A v x →
    ∀ a : Fin m → Cut V, Shortlist G (Relax.core x) (Relax.mask v (Relax.core x)) a →
      ∃ j, (a j).ready ∧ (a j).chosen = Y ∩ (a j).block

end GroupOptimization.GeneralDeltaIP.Stable
