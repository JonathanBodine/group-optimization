import GeneralDeltaChallenges.SampleSeries

/-! # Combining single and pair observations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

def Lists : Prop :=
  ∀ {X : Type} (G : Series X) {p : X → Prop} {q : X × X → Prop},
    (∀ᶠ x in G.one, p x) → (∀ᶠ z in G.pair, q z) → ∀ t : ℕ,
    ∃ f : Fin t → X, (∀ i, p (f i)) ∧ ∀ i j, i < j → q (f i,f j)

def Both : Prop :=
  ∀ {X : Type} (G : Series X) {p : X → Prop}, (∀ᶠ x in G.one, p x) →
    ∀ᶠ z : X × X in G.pair, p z.1 ∧ p z.2

end GroupOptimization.GeneralDeltaIP.Sample
