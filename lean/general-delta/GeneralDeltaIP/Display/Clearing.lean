import GeneralDeltaChallenges.Display
import GeneralDeltaIP.Cap.Bounds

/-! # Clearing one rational display

Number the rows and clear all entries by a common nonzero integer. Every
absolute full minor acquires the same positive integer multiplier, even
when the row type is empty.
-/

namespace GroupOptimization.GeneralDeltaIP.Display

open Matrix Schur Cap GroupConstrainedIP.MinorBounds
open scoped Pointwise

variable {r E : Type} {n : ℕ} {M : Matrix r E ℚ} {A : Matrix (Fin n) E ℤ}

private theorem clear (M : Matrix r E ℚ) [Finite r] [Finite E] (e : Fin n ≃ r) :
    ∃ (A : Matrix (Fin n) E ℤ) (c : ℤ), c ≠ 0 ∧
      A.map (Int.castRingHom ℚ) = (c : ℚ) • M.submatrix e id := by
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin n × E ↦ M (e p.1) p.2)
  have h (i : Fin n) (j : E) : ∃ z : ℤ, (z : ℚ) = (c.val : ℚ) * M (e i) j := by
    obtain ⟨z,hz⟩ := hc (i,j)
    exact ⟨z,by simpa only [algebraMap_int_eq,Int.coe_castRingHom,zsmul_eq_mul] using hz⟩
  choose a ha using h
  exact ⟨of a,c.val,mem_nonZeroDivisors_iff_ne_zero.mp c.property,Matrix.ext ha⟩

private theorem space_clear (e : Fin n ≃ r) {c : ℤ} (hc : c ≠ 0)
    (he : A.map (Int.castRingHom ℚ) = (c : ℚ) • M.submatrix e id) :
    rowSpace A = space M := by
  have h : Set.range (A.map (Int.castRingHom ℚ)).row = (c : ℚ) • Set.range M.row := by
    rw [he]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨e i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,rfl⟩
  rw [rowSpace,h,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr
    (Int.cast_ne_zero.mpr hc)),space]

variable [Fintype r] [DecidableEq r]

private theorem magnitude_clear (e : Fin n ≃ r) {c : ℤ}
    (he : A.map (Int.castRingHom ℚ) = (c : ℚ) • M.submatrix e id) (f : r → E) :
    (magnitude A (f ∘ e) : ℚ) = ((c.natAbs ^ n : ℕ) : ℚ) * |(M.submatrix id f).det| := by
  have hdet : ((A.submatrix id (f ∘ e)).det : ℚ) = (c : ℚ) ^ n * (M.submatrix id f).det := by
    rw [Int.cast_det]
    change ((A.map (Int.castRingHom ℚ)).submatrix id (f ∘ e)).det = _
    rw [he]
    change ((c : ℚ) • (M.submatrix id f).submatrix e e).det = _
    rw [det_smul,Fintype.card_fin,det_submatrix_equiv_self]
  rw [magnitude,Nat.cast_natAbs,Int.cast_abs,hdet,abs_mul,abs_pow,
    Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]

/-- Equality of the two lists up to a common scale. Multiplicities and
zero minors are irrelevant for both the spectrum and the content. -/
def Scaled (M : Matrix r E ℚ) (A : Matrix (Fin n) E ℤ) (k : ℕ) : Prop :=
  ∀ d : ℚ, d ≠ 0 → (d ∈ magnitudes M ↔ ∃ I, (magnitude A I : ℚ) = k * d)

theorem exists_scaled [Fintype E] (hne : (magnitudes M).Nonempty) :
    ∃ (A : Matrix (Fin (Fintype.card r)) E ℤ) (k : ℕ),
      k ≠ 0 ∧ Presents A (space M) ∧ Scaled M A k := by
  let e := (Fintype.equivFin r).symm
  obtain ⟨A,c,hc,he⟩ := clear M e
  let k := c.natAbs ^ Fintype.card r
  have hk : k ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr hc)
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hs : Scaled M A k := by
    intro d hd
    constructor
    · rintro ⟨_,f,rfl⟩
      exact ⟨_,magnitude_clear e he f⟩
    rintro ⟨I,hI⟩
    refine ⟨hd,I ∘ e.symm,mul_left_cancel₀ hkq ?_⟩
    rw [← hI,show k = c.natAbs ^ Fintype.card r from rfl,← magnitude_clear e he]
    simp [Function.comp_assoc]
  obtain ⟨d,hd⟩ := hne
  obtain ⟨I,hI⟩ := (hs d hd.1).mp hd
  refine ⟨A,k,hk,⟨?_,space_clear e hc he⟩,hs⟩
  apply (independent_iff_square (A.map (Int.castRingHom ℚ))ᵀ).mpr
  refine ⟨I,?_⟩
  have hi : (magnitude A I : ℚ) ≠ 0 := hI.symm ▸ mul_ne_zero hkq hd.1
  rw [magnitude,Nat.cast_natAbs,Int.cast_abs,abs_ne_zero,Int.cast_det] at hi
  rw [← transpose_submatrix,det_transpose]
  exact hi

end GroupOptimization.GeneralDeltaIP.Display
