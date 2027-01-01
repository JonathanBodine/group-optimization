import GeneralDeltaChallenges.Paper6Potential

/-! # Theorem 15.4. Two-sided readings with arbitrary local label functions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

/-- A designated reading is a difference of signed potentials, either
of which can be the ground. Its interval is [l,l+len−1]. -/
structure Part where
  n : ℕ
  C : Stable.Box.System (Fin n)
  c : Vec ℤ n
  s : ℕ
  R : Fin s → Reading n
  l : Fin s → ℤ
  len : Fin s → ℕ

namespace Part

variable (J : Part)

def p (i : Fin J.s) : Fin 3 → Site J.n := ![(J.R i).2,(J.R i).1,(J.R i).2]

def data := Value.pair (raw J.C) (.pair (.integerVector J.c) (.pair
  (.vec J.s fun i ↦ .pair (.rat (J.l i)) (.idx (J.len i)))
  (.vec J.s fun i ↦ .vec 3 fun a ↦ site (J.p i a))))

def valid (x : Fin J.n → ℤ) :=
  holds J.C x ∧ ∀ i, J.l i ≤ diff (J.R i) x ∧ diff (J.R i) x < J.l i + J.len i

def touch (i : Fin J.s) (v : Clause.Literal (Fin J.n)) := ∃ a, J.p i a = some v

/-- Only the placements, not the menu costs, enter the signed graph. -/
def system : Component :=
  ⟨J.n,J.s,J.C,J.c,fun _ ↦ ⟨0,Fin.elim0,Fin.elim0,fun i ↦ Fin.elim0 i⟩,J.p⟩

def packed (q : ℕ) :=
  (∀ j v a b, J.touch j (v,a) → J.touch j (v,b) → a = b) ∧ Clause.Packing J.system.palette q

end Part

structure Pairs where
  r : ℕ
  block : Fin r → Part

namespace Pairs

variable (P : Pairs)

abbrev Point := ∀ i, Fin (P.block i).n → ℤ
abbrev Index := Σ i, Fin (P.block i).s

def size := P.r + ∑ i, ((P.block i).n + (P.block i).s + ∑ j, (P.block i).len j)
def input : Value := .pair (.pair (.idx 1) (.rat 1)) (.vec P.r fun i ↦ (P.block i).data)
def code (x : P.Point) := Value.vec P.r fun i ↦ .integerVector (x i)
def feasible (x : P.Point) := ∀ i, (P.block i).valid (x i)
def profit (x : P.Point) := ∑ i, (P.block i).c ⬝ᵥ x i
def read (j : P.Index) (x : P.Point) := diff ((P.block j.1).R j.2) (x j.1)

def labels (d : ℕ) {H : Type} [AddCommGroup H] (f : P.Point → H) :=
  ∃ (a : P.Point →+ H) (b : ℕ) (t : Fin b → P.Point → H),
    (∀ i, ∃ S : Finset P.Index, S.card ≤ d ∧ ∀ x y,
      (∀ j ∈ S, P.read j x = P.read j y) → t i x = t i y) ∧
    ∀ x, f x = a x + ∑ i, t i x

def hits (g d : ℕ) (X : List P.Point) :=
  (∀ x ∈ X, P.feasible x) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : P.Point → H),
    Fintype.card H ≤ g → P.labels d f →
    ∀ x, P.feasible x → ∃ y ∈ X, f y = f x ∧ P.profit x ≤ P.profit y

end Pairs

/-- Sum of interval lengths is Ξ plus the number of designated readings.
Components are given separately with the same dense bound convention as
Theorem 16.1. No labels or label functions are supplied to this program. -/
def TwoVariable : Prop :=
  ∀ q g d : ℕ, ∃ (p : ICode) (u e : ℕ), ∀ P : Pairs, (∀ i, (P.block i).packed q) →
    Runs p u e P.size P.input fun v ↦ ∃ X, v = .list P.code X ∧ P.hits g d X

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
