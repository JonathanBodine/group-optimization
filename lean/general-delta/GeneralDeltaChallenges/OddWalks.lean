import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Basic

/-! # Odd closed walks and an integral vertex price -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

structure Graph (V : Type) where
  adj : V → V → Prop
  sym : ∀ ⦃x y⦄, adj x y → adj y x

variable {V : Type}

def Independent (G : Graph V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.adj x y

def Proper (G : Graph V) (A : Finset V) (b : V → Bool) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → G.adj x y → b x ≠ b y

def length (a : V → ℤ) (x y : V) := (a x + a y).toNat

def Nonneg (G : Graph V) (A : Finset V) (a : V → ℤ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → G.adj x y → 0 ≤ a x + a y

/-- Parity toggles on every step, including a step of length zero. -/
inductive Walk (G : Graph V) (A : Finset V) (a : V → ℤ) : V → V → Bool → ℕ → Prop
  | nil {x} (mem : x ∈ A) : Walk G A a x x false 0
  | step {x y z b l} (mem : x ∈ A) (edge : G.adj x y) (tail : Walk G A a y z b l) :
      Walk G A a x z (!b) (length a x y + l)

def Odd (G : Graph V) (A : Finset V) : Prop :=
  ∃ x n, Walk G A 0 x x true n

def Pack (G : Graph V) (A : Finset V) (r : ℕ) : Prop :=
  ∀ {m : ℕ} (B : Fin m → Finset V), (∀ i, B i ⊆ A) →
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) → (∀ i, Odd G (B i)) → m ≤ r

def Girth (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ) : Prop :=
  ∀ x n, Walk G A a x x true n → g ≤ n

def Bipartition : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V),
    ¬ Odd G A → ∃ b, Proper G A b

end GroupOptimization.GeneralDeltaIP.Stable
