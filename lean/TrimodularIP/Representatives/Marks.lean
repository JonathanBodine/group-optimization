import TrimodularIP.Representatives.Projection

/-!
# The marked-position consequence of Proposition 4.7(a)

This statement includes projection of unmarked positions and absorption of
components with trivial character, as used in the proof of the rainbow lemma.
Multiple marks may refer to the same coordinate. All quantities are real
except lattice vectors, the number of colors, and the color sums.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Function Circuits Sites

/-- The interface between the coloring proof and the rainbow lemma. -/
def ColoringSwitchMarks : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
    {X : κ → ι} {D : Set ι} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {p : ℕ} {δ β : ℝ},
  UnitSpace V →
  (p = 2 ∨ p = 3) →
  (∀ q, Circuit V q → |∑ k, q (X k)| ≤ 3) →
  (∃ x ∈ V, 0 ≤ x ∧ ∀ i, (∃ y ∈ V, y i ≠ 0) → 0 < x i) →
  (∀ k, X k ∈ D) →
  (∃ x ∈ V, 0 ≤ x ∧ support x = D) →
  (∀ q : ι → ℤ, realVec q ∈ inside V D → (p : ℤ) ∣ ∑ k, q (X k)) →
  (∀ x ∈ V, 0 ≤ x → 0 ≤ c x) →
  (∀ x ∈ inside V D, c x = 0) →
  (∀ q, Circuit V q → 0 ≤ q → ¬ (p : ℤ) ∣ ∑ k, q (X k) → β ≤ c (realVec q)) →
  0 < δ → δ * 216 ≤ β →
  ∃ color : κ → Fin p, ∀ q : ι → ℤ, realVec q ∈ V → 0 ≤ q →
    c (realVec q) < δ → ∀ i : Fin p,
      (p : ℤ) * (∑ k, if color k = i then q (X k) else 0) = ∑ k, q (X k)

end GroupOptimization.TrimodularIP.Representatives
