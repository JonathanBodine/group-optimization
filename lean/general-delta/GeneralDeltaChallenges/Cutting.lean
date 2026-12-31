import GeneralDeltaChallenges.Threshold

/-! # Cutting planes for a fixed integral threshold

This is the finite call bound in f3643ab20b20508c. A restricted linear
feasibility call returns a rational price or proves none exists. The
factor optimizer takes an integral objective and returns a relaxed word
of minimum cost, or none if the relaxed set is empty.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

structure Price (r : ℕ) where
  den : ℤ
  num : Fin r → ℤ
  pos : 0 < den

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def Price.val (p : Price r) (j : Fin r) : ℚ := (p.num j : ℚ) / p.den

def Price.objective (p : Price r) (W : Matrix (Fin r) (Fin N) ℤ)
    (c : Fin N → ℤ) : Fin N → ℤ :=
  p.den • c - Wᵀ *ᵥ p.num

/-- The two calls used by a single iteration. The oracles are functions,
so the recursion can be run with any deterministic implementations. -/
structure Oracles (N r : ℕ) where
  feasible : List (Fin N → ℤ) → Option (Price r)
  minimize : (Fin N → ℤ) → Option (Fin N → ℤ)

namespace Oracles

variable (O : Oracles N r) (P : Fiber N h r G) (I : Box N) (S : ℕ) (c : Fin N → ℤ) (V : ℤ)

def Valid : Prop :=
  (∀ xs, (∀ x ∈ xs, P.Relaxed I S x) →
    match O.feasible xs with
    | none => ¬ ∃ p, ∀ x ∈ xs, P.Cut c V x p
    | some p => ∀ x ∈ xs, P.Cut c V x p.val) ∧
  (∀ b, match O.minimize b with
    | none => ¬ ∃ x, P.Relaxed I S x
    | some x => P.Relaxed I S x ∧ ∀ y, P.Relaxed I S y → b ⬝ᵥ x ≤ b ⬝ᵥ y)

/-- A left result decides the threshold. A right result is a new cutting word. -/
def step (xs : List (Fin N → ℤ)) : Bool ⊕ (Fin N → ℤ) :=
  match O.feasible xs with
  | none => .inl false
  | some p =>
    let b := p.objective P.W c
    match O.minimize b with
    | none => .inl true
    | some x =>
      if p.den * V - p.num ⬝ᵥ P.t ≤ b ⬝ᵥ x then .inl true else .inr x

/-- No answer on exhausted fuel. A successful run never needs more
than one restricted feasibility and one pricing call per unit of fuel. -/
def run : ℕ → List (Fin N → ℤ) → Option Bool
  | 0, _ => none
  | k+1, xs => match O.step P c V xs with
    | .inl b => some b
    | .inr y => run k (y :: xs)

end Oracles

def Cutting : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G) (I : Box N)
    (S M : ℕ) (c : Fin N → ℤ) (V : ℤ) (O : Oracles N r),
    P.ThresholdAt S → (∀ i j, |P.W i j| ≤ (M : ℤ)) → O.Valid P I S c V →
    ∃ b : Bool, O.run P c V ((2 * N * M + 1)^r + 1) [] = some b ∧
      (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)

end GroupOptimization.GeneralDeltaIP.Gain
