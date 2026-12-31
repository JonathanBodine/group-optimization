import GeneralDeltaChallenges.Wave
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # A stable set missing few weighted edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

/-- The masses can be oriented arbitrarily, including use of both
orientations at once. -/
structure Loads (G : Graph V) (A : Finset V) (μ : V → V → ℚ) : Prop where
  nonneg : ∀ x y, 0 ≤ μ x y
  supported : ∀ x y, μ x y ≠ 0 → x ∈ A ∧ y ∈ A ∧ G.adj x y

def toll (μ : V → V → ℚ) (event : V → V → Prop) : ℚ :=
  ∑ x, ∑ y, if event x y then μ x y else 0

def missed (μ : V → V → ℚ) (S : Finset V) := toll μ (fun x y ↦ x ∉ S ∧ y ∉ S)

def price (μ : V → V → ℚ) (a : V → ℤ) : ℚ :=
  ∑ x, ∑ y, μ x y * (length a x y : ℚ)

def restrict (μ : V → V → ℚ) (B : Finset V) (x y : V) : ℚ :=
  if x ∈ B ∧ y ∈ B then μ x y else 0

def CheapWave : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V), C ⊆ A → C.card ≤ 4 → Nonneg G A a → 0 < g →
    ∀ μ, Loads G A μ →
      ∃ t < g, (g : ℚ) * toll μ (fun x y ↦ R.costs C x y t) ≤ 32 * price μ a

def EdgeLoss : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (r : ℕ), Pack G A r →
    ∀ (a : V → ℤ) (d : ℕ), 0 < d → Nonneg G A a → Girth G A a (2*d) →
      ∀ μ, Loads G A μ → ∃ S ⊆ A, Independent G S ∧
        (d : ℚ) * missed μ S ≤ 8 * r * price μ a

end GroupOptimization.GeneralDeltaIP.Stable
