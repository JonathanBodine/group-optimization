module

public import TrimodularChallenges.Main
public import GroupOptimization.Circuits.Rational

/-!
# Theorem 1.2 (thm:rep) · Representing a congruence on a TU kernel

The existence assertion allows real weights and prices. The algorithm
receives the equation matrix, modulus, row and two fraction arrays.
Its binary size parameter counts input words and maximum register width.
-/

@[expose] public section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Polyhedra IP GroupSFM.Machine GroupConstrainedIP

/-- The charge bound holds for circuits of either sign. Only nonnegative
charged circuits have to be covered. Congruence holds on the entire integer
kernel, including vectors with mixed signs. -/
def RepresentingCongruence : Prop :=
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (T : Matrix κ ι ℤ) (p : ℕ)
      (h : ι → ℤ) (x c : ι → ℝ),
    T.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
    (∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3) →
    x ∈ null T → 0 ≤ x → 0 ≤ c →
    (∀ q, Circuit (null T) q → 0 ≤ q → ¬ (p : ℤ) ∣ h ⬝ᵥ q → 1 ≤ c ⬝ᵥ realVec q) →
    ∃ a : ι → ℤ, (∀ y : ι → ℤ, T *ᵥ y = 0 → a ⬝ᵥ y ≡ h ⬝ᵥ y [ZMOD p]) ∧
      (∑ i, |(a i : ℝ)| * x i) ≤ 1170 * (c ⬝ᵥ x)) ∧
  ∃ (program : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (p : ℕ)
      (h : Vec ℤ n) (x c : Fractions n),
    let X : Vec ℝ n := fun i ↦ x.val i
    let C : Vec ℝ n := fun i ↦ c.val i
    let input := Value.pair (.integerMatrix T) (.pair (.idx p)
      (.pair (.integerVector h) (.pair (.fractions x) (.fractions c))))
    T.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
    (∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3) →
    X ∈ null T → 0 ≤ x.val → 0 ≤ c.val →
    (∀ q, Circuit (null T) q → 0 ≤ q → ¬ (p : ℤ) ∣ h ⬝ᵥ q → 1 ≤ C ⬝ᵥ realVec q) →
    Runs program d e (input.words + input.width) input (fun out ↦
      ∃ a : Vec ℤ n, out = .integerVector a ∧
        (∀ y : Vec ℤ n, T *ᵥ y = 0 → a ⬝ᵥ y ≡ h ⬝ᵥ y [ZMOD p]) ∧
        (∑ i, |(a i : ℝ)| * X i) ≤ 1170 * (C ⬝ᵥ X))

end GroupOptimization.TrimodularIP
