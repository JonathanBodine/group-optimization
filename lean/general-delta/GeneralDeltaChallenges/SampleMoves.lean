import GeneralDeltaChallenges.SampleSeries

/-! # Moving positions in a sequence of samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

/-- A role is moving if it selects different coordinates on different samples. -/
def moves (G : Series X) (i : X → ℤ) :=
  ∀ᶠ z : X × X in G.pair, i z.1 ≠ i z.2

def fixed (G : Series X) (i : X → ℤ) :=
  ∀ᶠ z : X × X in G.pair, i z.1 = i z.2

def Separation : Prop :=
  ∀ {X : Type} (G : Series X) (i j : X → ℤ), moves G i → ∀ d : ℤ,
    (∀ᶠ z : X × X in G.pair, d < |i z.1 - j z.2|) ∧
    (∀ᶠ z : X × X in G.pair, d < |i z.2 - j z.1|)

def Interior : Prop :=
  ∀ {X : Type} (G : Series X) (i n : X → ℤ), moves G i → fixed G n →
    (∀ᶠ x in G.one, 0 ≤ i x ∧ i x ≤ n x) →
    ∀ d : ℤ, ∀ᶠ x in G.one, d < i x ∧ i x + d < n x

def Offset : Prop :=
  ∀ {X : Type} (G : Series X) (i j : X → ℤ) (d : ℤ),
    (∀ᶠ x in G.one, |i x - j x| ≤ d) →
    ∃ t : ℤ, ∀ᶠ x in G.one, i x = j x + t

end GroupOptimization.GeneralDeltaIP.Sample
