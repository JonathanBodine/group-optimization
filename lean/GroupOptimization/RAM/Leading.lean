import GroupOptimization.Minimization.LinearBounds

/-!
# Leading blocks of a Gram matrix

The elimination algorithm starts at the identity and replaces one
column at a time. For a Gram matrix of independent columns, every
intermediate matrix is nonsingular. The proof also applies to the
empty matrix. No search for a nonsingular submatrix is needed.
-/

namespace GroupOptimization.GroupSFM.Elimination

open Matrix

variable {m n : ℕ}

def leading (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if j.val < k then A i j else (1 : Matrix (Fin n) (Fin n) ℚ) i j

def Regular (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ k ≤ n, (leading A k).det ≠ 0

variable (A : Matrix (Fin n) (Fin n) ℚ)

theorem leading_zero : leading A 0 = 1 := by ext i j; simp [leading]

theorem leading_full : leading A n = A := by ext i j; simp [leading]

theorem leading_succ (t : Fin n) :
    leading A (t.val + 1) = (leading A t.val).updateCol t (fun i ↦ A i t) := by
  ext i j
  by_cases he : j = t
  · subst j
    simp [leading]
  · rw [updateCol_ne he]
    have h : j.val < t.val + 1 ↔ j.val < t.val := by omega
    simp only [leading, Matrix.of_apply, h]

private def truncate (k : ℕ) (z : Fin n → ℚ) (i : Fin n) := if i.val < k then z i else 0

private theorem split_product (k : ℕ) (z : Fin n → ℚ) :
    leading A k *ᵥ z = A *ᵥ truncate k z + (z - truncate k z) := by
  conv => rhs; rhs; rw [← Matrix.one_mulVec (z - truncate k z)]
  ext i
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j.val < k <;> simp [leading, truncate, h]

private theorem gram_zero (T : Matrix (Fin m) (Fin n) ℚ)
    (hT : Function.Injective T.mulVec) (k : ℕ) (z : Fin n → ℚ)
    (hz : leading (Tᵀ * T) k *ᵥ z = 0) : z = 0 := by
  rw [split_product] at hz
  have hp : truncate k z ⬝ᵥ (z - truncate k z) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : i.val < k <;> simp [truncate, h]
  have hd := congrArg (fun y ↦ truncate k z ⬝ᵥ y) hz
  change truncate k z ⬝ᵥ (_ + _) = _ at hd
  rw [dotProduct_add, hp, add_zero, dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, dotProduct_self_eq_zero] at hd
  have he : truncate k z = 0 := hT (hd.trans T.mulVec_zero.symm)
  simpa [he] using hz

theorem gram_regular (T : Matrix (Fin m) (Fin n) ℚ)
    (hT : Function.Injective T.mulVec) : Regular (Tᵀ * T) := by
  intro k _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y h
  apply sub_eq_zero.mp
  apply gram_zero T hT k
  rw [mulVec_sub, h, sub_self]

end GroupOptimization.GroupSFM.Elimination
