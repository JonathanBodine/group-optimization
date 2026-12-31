import GeneralDeltaChallenges.MarkSpine

/-! # Uniform comparisons for triples of positions on a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

def Consistent {p : ℕ} (f : Fin p → Fin 3 → ℕ) : Prop :=
  ∀ i j k l : Fin p, i < j → k < l → ∀ a b, f i a < f j b ↔ f k a < f l b

def SelectOrder : Prop :=
  ∀ p : ℕ, ∃ s : ℕ, 3 ≤ s ∧ ∀ f : Fin s → Fin 3 → ℕ,
    ∃ q : Fin p → Fin s, StrictMono q ∧ Consistent (f ∘ q)

end GroupOptimization.GeneralDeltaIP.Mark
