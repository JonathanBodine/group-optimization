import GeneralDeltaChallenges.DisjointCap

/-! # Nonzero maximal minors of a block diagonal matrix

A surviving term of the determinant expansion matches each row with
a column from its own summand. The same permutation groups the columns
into the two square blocks, including blocks of size zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Cap.DisjointCap

open Matrix Finset

variable {ι κ : Type} {r s : ℕ}

def block (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    Matrix (Fin (r+s)) (ι ⊕ κ) ℤ :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id

private theorem matching {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm α, ∀ i, M i (σ i) ≠ 0 := by
  rw [← det_transpose, det_apply] at h
  obtain ⟨σ,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ,fun i hi ↦ nz ?_⟩
  rw [prod_eq_zero (f := fun j ↦ Mᵀ (σ j) j) (mem_univ i) hi, smul_zero]

private theorem factor_det (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ)
    (f : Fin r ⊕ Fin s → ι ⊕ κ)
    (nz : ((fromBlocks A 0 0 B).submatrix id f).det ≠ 0) :
    ∃ I J, ((fromBlocks A 0 0 B).submatrix id f).det.natAbs =
      magnitude A I * magnitude B J := by
  let M := (fromBlocks A 0 0 B).submatrix id f
  obtain ⟨σ,hσ⟩ := matching M nz
  have left (i : Fin r) : ∃ x, f (σ (.inl i)) = Sum.inl x := by
    have hi := hσ (.inl i)
    cases eq : f (σ (.inl i)) with
    | inl x => exact ⟨x,rfl⟩
    | inr y => simp [M,eq] at hi
  have right (j : Fin s) : ∃ y, f (σ (.inr j)) = Sum.inr y := by
    have hj := hσ (.inr j)
    cases eq : f (σ (.inr j)) with
    | inl x => simp [M,eq] at hj
    | inr y => exact ⟨y,rfl⟩
  choose I hI using left
  choose J hJ using right
  have eq : M.submatrix (Equiv.refl _) σ =
      fromBlocks (A.submatrix id I) 0 0 (B.submatrix id J) := by
    ext (i|i) (j|j) <;> simp [M,hI,hJ]
  have hd : |(M.submatrix (Equiv.refl _) σ).det| = |M.det| := by
    rw [abs_det_submatrix_equiv_equiv]
  rw [eq,det_fromBlocks_zero₂₁] at hd
  exact ⟨I,J,by simpa only [M, magnitude, Int.natAbs_abs, Int.natAbs_mul]
    using congrArg Int.natAbs hd.symm⟩

theorem block_bound {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) κ ℤ} {p q : ℕ}
    (ha : ∀ I, magnitude A I ≤ p) (hb : ∀ J, magnitude B J ≤ q)
    (f : Fin (r+s) → ι ⊕ κ) : magnitude (block A B) f ≤ p * q := by
  let g := f ∘ finSumFinEquiv
  have eq : ((block A B).submatrix id f).submatrix finSumFinEquiv finSumFinEquiv =
      (fromBlocks A 0 0 B).submatrix id g := by
    ext i j
    simp [block,g]
  rw [magnitude, ← det_submatrix_equiv_self finSumFinEquiv, eq]
  by_cases h : ((fromBlocks A 0 0 B).submatrix id g).det = 0
  · simp [h]
  obtain ⟨I,J,he⟩ := factor_det A B g h
  exact he.trans_le (Nat.mul_le_mul (ha I) (hb J))

end GroupOptimization.GeneralDeltaIP.Cap.DisjointCap
