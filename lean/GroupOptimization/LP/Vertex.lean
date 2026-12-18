import GroupOptimization.LP.Separate

/-!
# Vertex recovery by one extra optimization call

Paper II, Lemma 2.1. If the original polyhedron has an extreme point,
it has no lineality. Hence agreement on all row readings makes the
secondary optimizer unique, and consequently an extreme point. In
addition, the secondary LP cannot be unbounded when the first one
has a finite optimum.
-/

namespace GroupOptimization.LP

open Circuits Matrix Finset

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {c : Fin n → ℤ}
variable {x y : Fin n → ℝ}

theorem no_ray (hx : Maximal A b c x) (d : Fin n → ℝ) (hd : realMat A *ᵥ d ≤ 0) :
    realVec c ⬝ᵥ d ≤ 0 := by
  have h : x + d ∈ poly A b := by
    change realMat A *ᵥ _ ≤ b
    rw [mulVec_add]
    exact (add_le_of_nonpos_right hd).trans hx.1
  have he := hx.2 _ h
  rw [dotProduct_add] at he
  linarith

/-- Every perturbation row is bounded above along feasible rays. -/
theorem no_secondary_ray (hx : Maximal A b c x) (d : Fin n → ℝ)
    (hd : realMat A *ᵥ d ≤ 0) : realVec (perturb A c) ⬝ᵥ d ≤ 0 := by
  rw [price_eq, price_apply, lift_main]
  apply add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (no_ray hx d hd))
  refine sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  exact hd i

end GroupOptimization.LP
