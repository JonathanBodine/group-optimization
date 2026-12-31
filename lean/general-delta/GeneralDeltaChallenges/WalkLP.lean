import GeneralDeltaChallenges.Bias
import GeneralDeltaChallenges.FiniteLP

/-! # A compact linear program for certificates of low odd-walk loss -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

/-- Parity of a walk starting at a given root. -/
abbrev Node (V : Type) := V × Bool

variable {V : Type}

def arc (G : Graph V) (A : Finset V) (u v : Node V) : Prop :=
  u.1 ∈ A ∧ v.1 ∈ A ∧ G.adj u.1 v.1 ∧ u.2 ≠ v.2

abbrev Row (V : Type) := V ⊕ (V × Node V × Node V)
abbrev Col (V : Type) := V ⊕ (V × Node V)

namespace WalkLP

def unit {T : Type} (x y : T) : ℤ := if x = y then 1 else 0

def entries (G : Graph V) (A : Finset V) : Row V → Col V → ℤ
  | .inl _, .inl _ => 0
  | .inl z, .inr w => unit (z,(z,true)) w - unit (z,(z,false)) w
  | .inr (_,u,v), .inl x =>
      if arc G A u v then -(unit u.1 x + unit v.1 x) else 0
  | .inr (z,u,v), .inr w =>
      if arc G A u v then unit (z,u) w - unit (z,v) w else 0

/-- Each root contributes a difference of at least two between
its two copies. An arc costs the sum of its endpoint prices. -/
def model (G : Graph V) (A : Finset V) (w : V → ℤ) : FiniteLP.Problem (Row V) (Col V) where
  A := Matrix.of (entries G A)
  b := Sum.elim (fun _ ↦ -2) (fun _ ↦ 0)
  c := Sum.elim (fun x ↦ -w x) (fun _ ↦ 0)

abbrev Solution (V : Type) := FiniteLP.Witness (Row V) (Col V)

def fares (Z : Solution V) (x : V) := Z.x (.inl x)

def amount (Z : Solution V) (z : V) := Z.y (.inl z)

def traffic (G : Graph V) (A : Finset V) (Z : Solution V) (z : V) (u v : Node V) :=
  if arc G A u v then Z.y (.inr (z,u,v)) else 0

end WalkLP

variable [Fintype V]

def Supported (G : Graph V) (A : Finset V) (w : V → ℤ) : Prop :=
  ∃ μ, Loads G A μ ∧ ∀ x, mass μ x = w x

def Flow (f : Node V → Node V → ℤ) (z : V) (k : ℤ) : Prop :=
  0 ≤ k ∧ (∀ u v, 0 ≤ f u v) ∧ ∀ u,
    ∑ v, (f u v - f v u) = (if u = (z,false) then k else 0) - (if u = (z,true) then k else 0)

def Capacity (f : V → Node V → Node V → ℤ) (x : V) : ℤ :=
  ∑ z, ∑ b, ∑ v, (f z (x,b) v + f z v (x,b))

open WalkLP

def ValidModel : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ),
    Supported G A w → (model G A w).Ok ∧ (model G A w).Small 2

def PriceWitness : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z → Nonneg G A (fares Z) ∧ Girth G A (fares Z) (2*Z.p)

def Routed : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z →
      (∀ z, Flow (traffic G A Z z) z (amount Z z)) ∧
      (∀ x, Capacity (traffic G A Z) x = (Z.q : ℤ) * w x) ∧
      (Z.q : ℤ) * (w ⬝ᵥ fares Z) = 2 * Z.p * ∑ z, amount Z z

end GroupOptimization.GeneralDeltaIP.Stable
