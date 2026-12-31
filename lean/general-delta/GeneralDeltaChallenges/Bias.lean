import GeneralDeltaChallenges.EdgeLoss

/-! # Peeling while charging both ends of an edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

def mass (μ : V → V → ℚ) (x : V) : ℚ := ∑ y, (μ x y + μ y x)

def total (w : V → ℚ) (A : Finset V) : ℚ := ∑ x ∈ A, w x

def bit (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0

/-- While a positive endpoint is active, any adjacent negative
endpoint from the original region is also active. -/
def Guarded (G : Graph V) (U A : Finset V) (a : V → ℤ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ A, G.adj x y → a x < 0 → x ∈ A

def Roads.bias {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V) (t : ℕ) (x : V) : ℚ :=
  if x ∈ A ∧ R.marked C t x then (if a x < 0 then -1 else 1) else 0

def TwoColors : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V), C ⊆ A → Nonneg G A a → Guarded G U A a →
      ∀ t < g, ∃ (B : Finset V) (S : Bool → Finset V),
        B ⊆ A ∧ Guarded G U B a ∧
        (∀ x ∈ B, ∀ z ∈ C, g < 4*R.dist z x) ∧
        (∀ d, S d ⊆ A \ B ∧ Independent G (S d) ∧ ∀ x ∈ S d, ∀ y ∈ B, ¬ G.adj x y) ∧
        ∀ x, bit A x - bit B x - bit (S false) x - bit (S true) x = R.bias C t x

def CheapBias : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V), C ⊆ A → C.card ≤ 4 →
    A ⊆ U → Nonneg G U a → Guarded G U A a → 0 < g → ∀ μ, Loads G U μ →
      ∃ t < g, (g : ℚ) * (∑ x, mass μ x * R.bias C t x) ≤ 32 * price μ a

def WeightedGap : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (U : Finset V) (r : ℕ), Pack G U r →
    ∀ (a : V → ℤ) (d : ℕ), 0 < d → Nonneg G U a → Girth G U a (2*d) →
      ∀ μ, Loads G U μ → ∃ S ⊆ U, Independent G S ∧
        (d : ℚ) * (total (mass μ) U - 2*total (mass μ) S) ≤ 16 * r * price μ a

end GroupOptimization.GeneralDeltaIP.Stable
