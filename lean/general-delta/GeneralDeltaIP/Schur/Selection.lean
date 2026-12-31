import GeneralDeltaIP.Schur.Determinant
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import Mathlib.Logic.Equiv.Fintype

/-! # Putting a private basis first

The private rows of a nonsingular full minor are independent. They give
a nonsingular square submatrix supported on wing labels since no exterior
label can appear in it. Extending the selected positions to a permutation
preserves the absolute determinant.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Schur

open Matrix GroupConstrainedIP.MinorBounds

variable {X Y : Type} {p t q : ℕ} {A : Matrix (Fin p) X ℚ} {B : Matrix (Fin t) X ℚ}
  {C : Matrix (Fin t ⊕ Fin q) Y ℚ}

theorem select_private (f : Fin p ⊕ (Fin t ⊕ Fin q) → X ⊕ Y)
    (hf : ((block A B C).submatrix id f).det ≠ 0) :
    ∃ (I : Fin p → X) (g : Fin t ⊕ Fin q → X ⊕ Y),
      (A.submatrix id I).det ≠ 0 ∧
      |((block A B C).submatrix id f).det| =
        |((block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) g)).det| := by
  let M := (block A B C).submatrix id f
  let N := M.submatrix (Sum.inl : Fin p → Fin p ⊕ (Fin t ⊕ Fin q)) id
  have hM : LinearIndependent ℚ M.row :=
    linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hf))
  have hN : LinearIndependent ℚ Nᵀ.col := hM.comp Sum.inl Sum.inl_injective
  obtain ⟨k, hk⟩ := (independent_iff_square Nᵀ).mp hN
  rw [← transpose_submatrix, det_transpose] at hk
  have hi : Function.Injective k := by
    intro i j he
    by_contra hne
    exact hk (det_zero_of_column_eq hne (by simp [he]))
  have hx (i) : ∃ x : X, f (k i) = .inl x := by
    cases he : f (k i) with
    | inl x => exact ⟨x, rfl⟩
    | inr y =>
      exfalso
      apply hk
      apply det_eq_zero_of_column_eq_zero i
      intro j
      simp [N, M, block, he]
  choose I hI using hx
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl k Sum.inl_injective hi
  let g := fun j => f (σ (.inr j))
  have he : N.submatrix id k = A.submatrix id I := by
    ext i j
    simp [N, M, block, hI]
  have hm : M.submatrix (Equiv.refl _) σ =
      (block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) g) := by
    ext i (j | j)
    · simp [M, hσ, hI]
    · rfl
  refine ⟨I, g, he ▸ hk, ?_⟩
  rw [← hm, abs_det_submatrix_equiv_equiv]

theorem mem_magnitudes_iff (hA : unitFull A) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (d : ℚ) :
    d ∈ magnitudes (block A B C) ↔
      ∃ I : Fin p → X, (A.submatrix id I).det ≠ 0 ∧ d ∈ magnitudes (remaining A B C I) := by
  constructor
  · rintro ⟨hd, f, hf⟩
    have hn : ((block A B C).submatrix id f).det ≠ 0 := by
      intro h
      exact hd (hf.symm.trans (by rw [h, abs_zero]))
    obtain ⟨I, g, hI, he⟩ := select_private f hn
    rw [he, det_block A B C I g hI, abs_mul, hA I hI, one_mul] at hf
    exact ⟨I, hI, hd, g, hf⟩
  · rintro ⟨I, hI, hd, g, hg⟩
    refine ⟨hd, Sum.elim (Sum.inl ∘ I) g, ?_⟩
    rw [det_block A B C I g hI, abs_mul, hA I hI, one_mul, hg]

end GroupOptimization.GeneralDeltaIP.Schur
