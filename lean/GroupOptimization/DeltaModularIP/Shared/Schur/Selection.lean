import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype

/-! # Full-minor transfer across a private block

In the bounded wing argument we can retain the
columns after private elimination. For each nonsingular choice of private
columns we record the entire set of residual columns at that choice.
Repetitions and order are immaterial to the nonzero magnitudes.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Schur

open Matrix

variable {X Y : Type} {p t q : ℕ}

/-- A private block above the public rows, completed by arbitrary exterior columns. -/
def block (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) :
    Matrix (Fin p ⊕ (Fin t ⊕ Fin q)) (X ⊕ Y) ℚ :=
  fromBlocks A 0 (fromRows B 0) C

def unitFull (A : Matrix (Fin p) X ℚ) : Prop :=
  ∀ I : Fin p → X, (A.submatrix id I).det ≠ 0 → |(A.submatrix id I).det| = 1

def residual (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ) (I : Fin p → X) :
    Matrix (Fin t) X ℚ :=
  B - B.submatrix id I * (A.submatrix id I)⁻¹ * A

def records (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ) : Set (Set (Fin t → ℚ)) :=
  {S | ∃ I, (A.submatrix id I).det ≠ 0 ∧ S = Set.range (residual A B I).col}

def remaining (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → X) :
    Matrix (Fin t ⊕ Fin q) (X ⊕ Y) ℚ :=
  fromCols (fromRows (residual A B I) 0) C

def magnitudes {r E : Type} [Fintype r] [DecidableEq r] (M : Matrix r E ℚ) : Set ℚ :=
  {d | d ≠ 0 ∧ ∃ f : r → E, |(M.submatrix id f).det| = d}

end GroupOptimization.DeltaModularIP.Shared.Schur

end

/-! # Eliminating a private basis in a full minor

Elimination leaves the exterior columns unchanged. Every other remaining
column is obtained by padding its public residual with zeros.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Schur

open Matrix

variable {X Y : Type} {p t q : ℕ}

theorem det_block (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → X) (f : Fin t ⊕ Fin q → X ⊕ Y)
    (hI : (A.submatrix id I).det ≠ 0) :
    ((block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) f)).det =
      (A.submatrix id I).det * ((remaining A B C I).submatrix id f).det := by
  let P := A.submatrix id I
  let R : Matrix (Fin t ⊕ Fin q) (Fin p) ℚ := fromRows (B.submatrix id I) 0
  let V : Matrix (Fin p) (X ⊕ Y) ℚ := fromCols A 0
  let W := fromCols (fromRows B (0 : Matrix (Fin q) X ℚ)) C
  have he : (block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) f) =
      fromBlocks P (V.submatrix id f) R (W.submatrix id f) := by
    ext (i | i) (j | j)
    · rfl
    · simp [block, V]
      cases f j <;> rfl
    · cases i <;> rfl
    · simp [block, W]
      cases f j <;> rfl
  have hr : W - R * P⁻¹ * V = remaining A B C I := by
    unfold R V W
    rw [fromRows_mul, Matrix.zero_mul, mul_fromCols, Matrix.mul_zero, fromRows_mul,
      Matrix.zero_mul]
    ext (i | i) (j | j) <;> simp [remaining, residual, P]
  let _ : Invertible P := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hI)
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv, ← hr]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Schur

/-! # Putting a private basis first

The private rows of a nonsingular full minor are independent. They give
a nonsingular square submatrix supported on wing labels since no exterior
label can appear in it. Extending the selected positions to a permutation
preserves the absolute determinant.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Schur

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

end GroupOptimization.DeltaModularIP.Shared.Schur

/-! # Transferring full minors via the public residual columns

In one direction each residual record need only be contained in a record
on the new wing. We transport the selected columns in their original order
and keep all exterior labels. The transferred determinant itself rules
out repetitions when the original magnitude is nonzero.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Schur

open Matrix

variable {X X' Y : Type} {p p' t q : ℕ}
  {A : Matrix (Fin p) X ℚ} {B : Matrix (Fin t) X ℚ}
  {A' : Matrix (Fin p') X' ℚ} {B' : Matrix (Fin t) X' ℚ}
  {I : Fin p → X} {I' : Fin p' → X'}

theorem remaining_mono (C : Matrix (Fin t ⊕ Fin q) Y ℚ)
    (h : Set.range (residual A B I).col ⊆ Set.range (residual A' B' I').col) :
    magnitudes (remaining A B C I) ⊆ magnitudes (remaining A' B' C I') := by
  have hx (x : X) : ∃ x' : X', (residual A' B' I').col x' = (residual A B I).col x :=
    h ⟨x, rfl⟩
  choose g hg using hx
  have he (f : Fin t ⊕ Fin q → X ⊕ Y) :
      (remaining A' B' C I').submatrix id (Sum.map g id ∘ f) =
        (remaining A B C I).submatrix id f := by
    ext i j
    simp only [submatrix_apply, Function.comp_apply, id_eq]
    cases f j with
    | inr y => rfl
    | inl x =>
      cases i with
      | inl i => exact congrFun (hg x) i
      | inr i => rfl
  rintro d ⟨hd, f, hf⟩
  exact ⟨hd, Sum.map g id ∘ f, by rw [he, hf]⟩

theorem block_mono (C : Matrix (Fin t ⊕ Fin q) Y ℚ)
    (hA : unitFull A) (hA' : unitFull A')
    (h : ∀ S ∈ records A B, ∃ S' ∈ records A' B', S ⊆ S') :
    magnitudes (block A B C) ⊆ magnitudes (block A' B' C) := by
  intro d hd
  obtain ⟨I, hI, hm⟩ := (mem_magnitudes_iff hA B C d).mp hd
  obtain ⟨_, ⟨I', hI', rfl⟩, hs⟩ := h _ ⟨I, hI, rfl⟩
  exact (mem_magnitudes_iff hA' B' C d).mpr ⟨I', hI', remaining_mono C hs hm⟩

/-- The residue sets suffice uniformly for every exterior matrix. -/
theorem schurTransfer :
    ∀ {X X' Y : Type} {p p' t q : ℕ}
      (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
      (A' : Matrix (Fin p') X' ℚ) (B' : Matrix (Fin t) X' ℚ)
      (C : Matrix (Fin t ⊕ Fin q) Y ℚ),
      unitFull A → unitFull A' → records A B = records A' B' →
      magnitudes (block A B C) = magnitudes (block A' B' C) := by
  intro X X' Y p p' t q A B A' B' C hA hA' h
  exact Set.Subset.antisymm
    (block_mono C hA hA' fun S hS => ⟨S, h ▸ hS, Set.Subset.rfl⟩)
    (block_mono C hA' hA fun S hS => ⟨S, h.symm ▸ hS, Set.Subset.rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Schur
