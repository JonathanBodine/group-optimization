import GeneralDeltaChallenges.OddWalks

/-! # Covering a shortest odd walk with four centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type}

structure Roads (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ) where
  dist : V → V → ℕ
  color : V → V → Bool
  le : ∀ ⦃x y b n⦄, Walk G A a x y b n → dist x y ≤ n
  step : ∀ z ∈ A, ∀ x ∈ A, ∀ y ∈ A, G.adj x y → dist z x ≤ dist z y + length a x y
  proper : ∀ z ∈ A, ∀ x ∈ A, ∀ y ∈ A, G.adj x y →
    dist z x + dist z y + length a x y < g → color z x ≠ color z y

def RoadMap : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ),
    Girth G A a g → Nonempty (Roads G A a g)

def FourCenters : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ),
    0 < g → ∀ x, Walk G A a x x true g → ∀ R : Roads G A a g,
    ∃ C B : Finset V, C ⊆ A ∧ C.card ≤ 4 ∧ B ⊆ A ∧ Odd G B ∧
      ∀ y ∈ B, ∃ z ∈ C, 4 * R.dist z y ≤ g

end GroupOptimization.GeneralDeltaIP.Stable
