import GeneralDeltaChallenges.Bias
import GeneralDeltaChallenges.FiniteLP

/-! # Fractional stable sets and their edge prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type}

/-- The upper bound is zero off the active set. Loops count their endpoint twice. -/
structure Feasible (G : Graph V) (A : Finset V) (x : V → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  upper : ∀ i, x i ≤ 1
  outside : ∀ i, i ∉ A → x i = 0
  edge : ∀ i ∈ A, ∀ j ∈ A, G.adj i j → x i + x j ≤ 1

abbrev Row (V : Type) := V ⊕ V ⊕ (V × V)

def active (G : Graph V) (A : Finset V) (i j : V) : Prop :=
  i ∈ A ∧ j ∈ A ∧ G.adj i j

def unit (i j : V) : ℤ := if i = j then 1 else 0

def entries (G : Graph V) (A : Finset V) : Row V → V → ℤ
  | .inl i, k => -unit i k
  | .inr (.inl i), k => unit i k
  | .inr (.inr (i,j)), k => if active G A i j then unit i k + unit j k else 0

def model (G : Graph V) (A : Finset V) (w : V → ℤ) : FiniteLP.Problem (Row V) V where
  A := Matrix.of (entries G A)
  b := Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ if i ∈ A then 1 else 0) (fun _ ↦ 1))
  c := w

abbrev Solution (V : Type) := FiniteLP.Witness (Row V) V

def point (Z : Solution V) (i : V) : ℚ := Z.x i / (Z.p : ℚ)

def prices (G : Graph V) (A : Finset V) (Z : Solution V) (i j : V) : ℚ :=
  if active G A i j then Z.y (.inr (.inr (i,j))) / (Z.q : ℚ) else 0

variable [Fintype V]

def profit (w : V → ℤ) (x : V → ℚ) := ∑ i, (w i : ℚ) * x i

structure Optimal (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ)
    : Prop extends Feasible G A x where
  best : ∀ y, Feasible G A y → profit w y ≤ profit w x

/-- The mass includes both orientations. At a fractional vertex
neither bound contributes to the price. -/
structure Prices (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ)
    (μ : V → V → ℚ) : Prop where
  loads : Loads G A μ
  tight : ∀ i j, 0 < μ i j → x i + x j = 1
  fractional : ∀ i, 0 < x i → x i < 1 → mass μ i = w i
  one : ∀ i, x i = 1 → mass μ i ≤ w i
  zero : ∀ i ∈ A, x i = 0 → (w i : ℚ) ≤ mass μ i

def ValidModel : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ),
    (model G A w).Ok ∧ (model G A w).Small 2

def Certified : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z →
      Optimal G A w (point Z) ∧ Prices G A w (point Z) (prices G A Z)

end GroupOptimization.GeneralDeltaIP.Stable.Relax
