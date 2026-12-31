import GeneralDeltaChallenges.PriceLP

/-! # Restricted price test using the original data

Rows are centered gains. An upper bound on the size of the entries is
available before the first cut and remains valid under pin extensions.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {N h r : ℕ} {G : Type}

def Fiber.rows (P : Fiber N h r G) (xs : List (Fin N → ℤ)) :
    Matrix (Fin xs.length) (Fin r) ℤ :=
  Matrix.of fun i j ↦ (P.W *ᵥ xs.get i) j - P.t j

def bounds (c : Fin N → ℤ) (V : ℤ) (xs : List (Fin N → ℤ)) (i : Fin xs.length) : ℤ :=
  c ⬝ᵥ xs.get i - V

def Fiber.testReply (P : Fiber N h r G) (c : Fin N → ℤ) (V : ℤ)
    (xs : List (Fin N → ℤ)) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ p, ∀ x ∈ xs, P.Cut c V x p) ∨
    ∃ p : Price r, out = withResult p.encode ∧ ∀ x ∈ xs, P.Cut c V x p.val

def StoredLP : Prop :=
  ∃ (code : ICode) (d e : ℕ), ∀ {N h r : ℕ} {G : Type} (P : Fiber N h r G)
    (M : ℕ) (c : Fin N → ℤ) (V : ℤ) (xs : List (Fin N → ℤ)) (I : Box N),
    (∀ x ∈ xs, I.Contains x) → (∀ i j, |P.W i j| ≤ (M : ℤ)) →
    (∀ i, |P.t i| ≤ ((N * M : ℕ) : ℤ)) →
    let B := (2*N*M).size
    Runs code d e (xs.length + r + B) (priceInput B (P.rows xs) (bounds c V xs))
      (P.testReply c V xs)

end GroupOptimization.GeneralDeltaIP.Gain
