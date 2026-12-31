import GeneralDeltaChallenges.JourneyPrices

/-! # Disjoint paths with monotone integer heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Timed {D : Digraph V} (L : Linkage D n) (S T : Finset V) (H : V → V → Prop)
    (a b : V → ℤ) : Prop where
  node : ∀ x, a x ≤ b x
  jumps : ∀ x, a x < b x → L.UsesVertex x
  free : ∀ x y, x ∉ T → y ∉ S → D.Adj x y → H x y → a y ≤ b x
  step : ∀ ⦃x y⦄, L.arcGraph.Adj x y → b x ≤ a y
  paid : ∀ ⦃x y⦄, L.arcGraph.Adj x y → ¬ H x y → b x < a y

def Reroute : Prop :=
  ∀ {V : Type} [Fintype V] {n : ℕ} (D : Digraph V) (S T : Finset V) (H : V → V → Prop)
    (L : Linkage D n), L.starts = S → L.ends = T →
      ∃ (Q : Linkage D n) (a b : V → ℤ), Q.starts = S ∧ Q.ends = T ∧ Timed Q S T H a b

end GroupOptimization.GeneralDeltaIP.Journey
