import GeneralDeltaIP.Laplace.Expansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Bounding the two-block Laplace expansion

A permutation contributing to a row set puts its restricted matrix
in block triangular form. The permutation sign disappears under absolute
value, leaving the product of two maximal minor magnitudes.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix Finset Equiv

namespace Laplace

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ)

theorem abs_det_leftRows (σ : Perm (A ⊕ B)) :
    |(restrictLeft X Y (leftRows σ)).det| =
      |(X.submatrix (σ ∘ Sum.inl) id).det| * |(Y.submatrix (σ ∘ Sum.inr) id).det| := by
  have block : (restrictLeft X Y (leftRows σ)).submatrix σ id =
      fromBlocks (X.submatrix (σ ∘ Sum.inl) id) (Y.submatrix (σ ∘ Sum.inl) id)
        0 (Y.submatrix (σ ∘ Sum.inr) id) := by
    ext (i | i) (j | j) <;> simp [restrictLeft, mem_leftRows, notMem_leftRows]
  have h := congrArg abs (det_permute σ (restrictLeft X Y (leftRows σ)))
  rw [block, det_fromBlocks_zero₂₁, abs_mul] at h
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simpa [hs] using h.symm

theorem abs_det_restrictLeft_le (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : ∀ e : A → A ⊕ B, |(X.submatrix e id).det| ≤ x)
    (hY : ∀ e : B → A ⊕ B, |(Y.submatrix e id).det| ≤ y)
    (s : Finset (A ⊕ B)) (hs : s.card = Fintype.card A) :
    |(restrictLeft X Y s).det| ≤ x * y := by
  by_cases h : ∃ σ, leftRows σ = s
  · obtain ⟨σ, rfl⟩ := h
    rw [abs_det_leftRows]
    exact mul_le_mul (hX _) (hY _) (abs_nonneg _) hx
  · rw [det_restrictLeft X Y s hs, sum_eq_zero, abs_zero]
    · exact mul_nonneg hx hy
    · intro σ hσ
      exact (h ⟨σ, (mem_filter.mp hσ).2⟩).elim

end Laplace

open Laplace

theorem laplace : Laplace := by
  intro A B _ _ _ _ X Y x y hx hy hX hY
  rw [det_fromCols_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun s hs =>
    abs_det_restrictLeft_le X Y x y hx hy hX hY s (mem_powersetCard.mp hs).2).trans ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_sum, mul_assoc]

end GroupOptimization.GeneralDeltaIP.Intersection
