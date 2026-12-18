import GroupOptimization.Circuits.Bound
import GroupOptimization.Circuits.Complement
import GroupOptimization.Circuits.Orthogonal

/-!
# Orthogonal invariance of normalized maximal minors

Paper II, Lemma E.2. For integral bases of complementary orthogonal
spaces, fix one nonzero minor on each side. The cross-product formula
shows that their complementary minors are also nonzero and supplies
a single scale comparison for all remaining minors.
-/

namespace GroupOptimization.Circuits

open Matrix

variable {ι : Type} [Fintype ι] {r s : ℕ}
variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
variable {U : Submodule ℝ (ι → ℝ)}

theorem orth_height (ha : Full A) (hb : Full B) (h : columns B = orth (columns A)) :
    height A = height B := by
  have hd := orth_dim A
  rw [ha.dim, ← h, hb.dim] at hd
  have hp := orth_mul h.le
  obtain ⟨i, hi⟩ := ha.nonzero
  obtain ⟨j, hj⟩ := hb.nonzero
  have exA (i : Fin r → ι) (hi : magn A i ≠ 0) : ∃ e : Split ι r s, left e = i :=
    extend_left hd (injective_of_det (Int.natAbs_ne_zero.mp hi))
  have exB (j : Fin s → ι) (hj : magn B j ≠ 0) : ∃ e : Split ι r s, right e = j :=
    extend_right hd (injective_of_det (Int.natAbs_ne_zero.mp hj))
  obtain ⟨e, rfl⟩ := exA i hi
  obtain ⟨f, rfl⟩ := exB j hj
  have hne : magn B (right e) ≠ 0 :=
    right_ne_zero_of_mul ((complementary hp e f) ▸ mul_ne_zero hi hj)
  have aux (w : Split ι r s) :
      magn B (right e) * magn A (left w) = magn A (left e) * magn B (right w) := by
    rw [mul_comm, complementary hp w e]
  refine normalizedMax_eq hne hi ?_ ?_
  · intro k hk
    obtain ⟨w, rfl⟩ := exA k hk
    exact ⟨right w, aux w⟩
  · intro k hk
    obtain ⟨w, rfl⟩ := exB k hk
    exact ⟨left w, aux w⟩

/-- The normalized maximal minor parameter agrees with its dual. -/
theorem mu_orth (h : Stable U) : mu U = mu (orth U) := by
  obtain ⟨r, A, ha, rfl⟩ := h.frame
  obtain ⟨s, B, hb, hs⟩ := h.orth.frame
  rw [← hs, ha.mu_eq, hb.mu_eq]
  exact orth_height ha hb hs

end GroupOptimization.Circuits
