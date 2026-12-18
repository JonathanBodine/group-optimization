import GroupOptimization.IP.UnitElimination

/-!
# Invariants of elimination on an augmented TU matrix

For arbitrary rectangular T start at the matrix [T I; I 0]. Denote
the bottom blocks by F and D. Maintain F = I + D T, and the upper left
block T F. At completion F projects onto the kernel of T. Its nonzero
columns are fundamental circuits.
-/

namespace GroupOptimization.IP.Elimination

open Polyhedra Matrix

variable {p n : ℕ} {T : Mat ℤ p n}

/-- Row and column dimensions of the augmented matrix. -/
abbrev Tableau (p n : ℕ) :=
  Matrix (Fin p ⊕ Fin n) (Fin n ⊕ Fin p) ℤ

def start (T : Mat ℤ p n) : Tableau p n := fromBlocks T 1 1 0

def left (M : Tableau p n) : Mat ℤ n n := M.submatrix Sum.inr Sum.inl

def right (M : Tableau p n) : Mat ℤ n p := M.submatrix Sum.inr Sum.inr

/-- The fixed identity block in the lower half of the left columns. -/
def anchor (i : Fin p ⊕ Fin n) (j : Fin n) : ℤ :=
  Sum.elim (fun _ ↦ 0) (fun u ↦ (1 : Mat ℤ n n) u j) i

/-- All invariants use the original T. For each index in F, either the
column is zero or its row is the corresponding identity row. -/
structure Good (T : Mat ℤ p n) (M : Tableau p n) : Prop where
  tu : TotallyUnimodular M
  rows : ∀ i j, M i (.inl j) = anchor i j + ∑ t, M i (.inr t) * T t j
  cols : ∀ i j, M (.inl i) (.inl j) = ∑ t, T i t * M (.inr t) (.inl j)
  shape : ∀ j, (∀ i, M (.inr i) (.inl j) = 0) ∨
    ∀ v, M (.inr j) (.inl v) = (1 : Mat ℤ n n) j v

theorem good_start (h : TotallyUnimodular T) : Good T (start T) := by
  constructor
  · change TotallyUnimodular ((T.fromCols 1).fromRows ((1 : Mat ℤ n n).fromCols
      (0 : Mat ℤ n p)))
    apply h.fromCols_one.fromRows_unitlike
    intro _ i
    refine ⟨Sum.inl i, 1, ?_⟩
    ext (j | j)
    · simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    · simp
  · rintro (i | i) j
    · simp [start, anchor, Matrix.one_apply]
    · simp [start, anchor]
  · intro i j
    simp [start, Matrix.one_apply]
  · intro j
    exact Or.inr fun _ ↦ rfl

variable {M : Tableau p n} {r : Fin p} {c : Fin n}

/-- Kill the pivot row and column by a rank-one update on all blocks. -/
def reduce (M : Tableau p n) (r : Fin p) (c : Fin n) : Tableau p n :=
  erase M (.inl r) (.inl c)

theorem Good.reduce (h : Good T M) (hne : M (.inl r) (.inl c) ≠ 0) :
    Good T (reduce M r c) := by
  refine ⟨erase_tu h.tu hne, ?_, ?_, ?_⟩
  · intro i j
    simp only [Elimination.reduce, erase, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [h.rows i j, h.rows (.inl r) j]
    simp only [anchor, Sum.elim_inl]
    ring
  · intro i j
    simp only [Elimination.reduce, erase, mul_sub, Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul]
    rw [h.cols i j, h.cols i c]
  intro j
  by_cases he : j = c
  · subst j
    exact Or.inl fun _ ↦ erase_col h.tu hne _
  rcases h.shape j with hz | hi
  · have hj : M (.inl r) (.inl j) = 0 := by
      rw [h.cols r j]
      simp [hz]
    exact Or.inl fun _ ↦ by simp [Elimination.reduce, erase, hz, hj]
  exact Or.inr fun v ↦ by simp [Elimination.reduce, erase, hi, Matrix.one_apply, he]

theorem Good.left_eq (h : Good T M) : left M = 1 + right M * T := by
  ext i j
  exact h.rows (.inr i) j

theorem Good.prod (h : Good T M) (i : Fin p) (j : Fin n) :
    (T * left M) i j = M (.inl i) (.inl j) := (h.cols i j).symm

end GroupOptimization.IP.Elimination
