module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.MinorSets

/-!
# Theorem 15.5. A restriction on all minors
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- The numerical hypothesis of Theorem 15.5. The parameter is existential.
Repeated indices only contribute zero minors. -/
def AllInMinorSet (A : Matrix (Fin p) (Fin n) ℤ) : Prop :=
  ∃ a : ℤ, PermittedParameter a ∧
    ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n), InMinorSet a (A.submatrix I J).det

open Polynomial

/-- Polynomial form of Theorem 15.5. Here X denotes the indeterminate λ. -/
def PolynomialMinors (M : Matrix (Fin p) (Fin n) ℤ[X]) : Prop :=
  ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n),
    let f := (M.submatrix I J).det
    f = 0 ∨ f = 1 ∨ f = -1 ∨ f = X ∨ f = -X ∨ f = X + 1 ∨ f = -(X + 1) ∨
      f = 2 * X + 1 ∨ f = -(2 * X + 1)

/-- In Theorem 15.5 one-entry minors force affine entries. Store the constant matrix
with the intervals, then the linear coefficient matrix and evaluation point. -/
def polynomialInput (L : Labelling.{0} n) (c : Fractions n) (M : Matrix (Fin p) (Fin n) ℤ[X])
    (a : ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ) : Value :=
  .pair (boxInput L c (M.map fun f ↦ f.coeff 0) l u l' u')
    (.pair (Value.integerMatrix (M.map fun f ↦ f.coeff 1)) (.rat a))

/-- Theorem 15.5 (A restriction on all minors).
For fixed G, solve the interval problem in deterministic strongly polynomial time at arbitrary
rank when every minor lies in one allowed S(a), with a unknown. The polynomial version works at
every integer evaluation of the given matrix in λ. -/
theorem allMinorsRestriction :
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → AllInMinorSet A →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u')
          (BoxOptimum L c A l u l' u')) ∧
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (M : Matrix (Fin p) (Fin n) ℤ[X]) (a : ℤ)
        (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → PolynomialMinors M →
        Solves q d e (p + n + L.m) (polynomialInput L c M a l u l' u')
          (BoxOptimum L c (M.map (eval a)) l u l' u')) := by
  sorry

end GroupConstrainedIP
end GroupOptimization
