import GeneralDeltaChallenges.Paper6Potential

/-! # Theorem 16.1. Signed potentials in the paper's cyclic-difference convention -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

/-- The four-value hypothesis of (16.1) checks only finite entries. -/
def RootCosts (T : Rows) :=
  0 < T.m → ∃ l u C, Tables.Costs T.menu l u C ∧
    ∀ x a b : Triple, Tables.root a → Tables.root b → (a = b ∨ a ⬝ᵥ b = 1) →
      Tables.Box l u x → Tables.Box l u (x+a) → Tables.Box l u (x+b) →
      Tables.Box l u (x+a+b) → C (x+a) + C (x+b) ≤ C x + C (x+a+b)

structure Good (J : Component) (q : ℕ) : Prop where
  costs : ∀ i, RootCosts (J.T i)
  consistent : ∀ j v a b, J.touch j (v,a) → J.touch j (v,b) → a = b
  packed : Clause.Packing J.palette q

/-- Store a terminal triple as (-y₃,-y₁,-y₂). A common reversal of
the three signs leaves every pair sign in the link graph unchanged. -/
def terminal (J : Component) (i : Fin J.s) (x : Vec ℤ J.n) : Triple :=
  fun a ↦ -value x (J.p i (a+1))

def cycd (y : Triple) : Triple := ![y 2 - y 0, y 0 - y 1, y 1 - y 2]

def feasible (P : Cluster) (x : P.Point) :=
  ∀ i, holds (P.part i).C (x i).1 ∧ ∀ j, ((P.part i).T j).q ((x i).2 j) =
    cycd (terminal (P.part i) j (x i).1)

/-- The linear cost is stored with reversed sign. -/
def cost (P : Cluster) (x : P.Point) :=
  ∑ i, ((-(P.part i).w) ⬝ᵥ (x i).1 + ∑ j, ((P.part i).T j).c ((x i).2 j))

def Covers (P : Cluster) (g d : ℕ) (X : List P.Point) :=
  (∀ x ∈ X, feasible P x) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : P.Point → H),
    Fintype.card H ≤ g → P.Labels d f →
    ∀ x, feasible P x → ∃ y ∈ X, f y = f x ∧ cost P y ≤ cost P x

/-- Input components may be grouped as long as each group satisfies the
packing bound. Upper bounds include a redundant finite cap on all variables. -/
def TablesOnPotentials : Prop :=
  ∀ q g d : ℕ, ∃ (alg : ICode) (u e : ℕ), ∀ P : Cluster, (∀ i, Good (P.part i) q) →
    Runs alg u e P.size P.input fun v ↦ ∃ X, v = .list P.code X ∧ Covers P g d X

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
