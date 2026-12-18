import GroupOptimization.Affine.Endpoints

/-!
# Symbolic alphabet

Paper II, Theorem 15.5. Every input entry is affine, so its two
coefficients give the entire polynomial. To force the rank-one
condition it suffices to evaluate the promised polynomial minors
at the single safe value three.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra Polynomial

variable {ι κ : Type} {M : Matrix ι κ ℤ[X]} {p : ℤ[X]}

/-- The symbolic list of possible determinants. -/
def Symbol (p : ℤ[X]) : Prop :=
  p = 0 ∨ p = 1 ∨ p = -1 ∨ p = X ∨ p = -X ∨ p = X+1 ∨ p = -(X+1) ∨
    p = 2*X+1 ∨ p = -(2*X+1)

/-- Full square-minor hypothesis, including the one-entry minors. -/
def Symbolic (M : Matrix ι κ ℤ[X]) : Prop :=
  ∀ k (f : Fin k → ι) (g : Fin k → κ), Symbol (M.submatrix f g).det

theorem Symbol.eval_allowed (h : Symbol p) (a : ℤ) : Allowed a (eval a p) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Allowed] <;>
    simp only [← Int.natCast_natAbs] <;> omega

theorem Symbol.eval_exact (h : Symbol p) (a : ℤ) :
    eval a p = p.coeff 0 + a * p.coeff 1 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [two_mul, Polynomial.coeff_one] <;> ring

/-- Integer array of coefficients at a specified order. -/
def coeffs (M : Matrix ι κ ℤ[X]) (i : ℕ) := M.map (fun p ↦ p.coeff i)

theorem Symbolic.alphabet (h : Symbolic M) (a : ℤ) : Alphabet a (M.map (eval a)) := by
  intro k f g
  have he : ((M.map (eval a)).submatrix f g).det = eval a (M.submatrix f g).det :=
    ((evalRingHom a).map_det (M.submatrix f g)).symm
  rw [he]
  exact (h k f g).eval_allowed a

theorem Symbolic.line (h : Symbolic M) (a : ℤ) :
    M.map (eval a) = Affine.line a (coeffs M 0) (coeffs M 0 - coeffs M 1) := by
  rw [Affine.line, sub_sub_cancel]
  ext i j
  have he := h 1 (fun _ ↦ i) (fun _ ↦ j)
  rw [det_fin_one] at he
  exact he.eval_exact a

end GroupOptimization.Affine
