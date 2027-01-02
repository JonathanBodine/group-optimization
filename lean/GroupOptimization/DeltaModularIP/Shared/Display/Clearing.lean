import GroupOptimization.DeltaModularIP.Shared.Cap.Bounds
import GroupOptimization.DeltaModularIP.Shared.Schur.Selection

/-! # Rational displays and primitive minor spectra

The finite replacement argument compares sets of
absolute full minors of rational matrices. It permits a different number
of private rows and columns on the two sides of a replacement.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Display

open Schur Cap

def space {r E : Type} (M : Matrix r E ℚ) : Submodule ℚ (E → ℚ) :=
  Submodule.span ℚ (Set.range M.row)

def ratio (D : ℕ) : Set ℚ :=
  {d | ∃ a b : ℕ, 0 < a ∧ a ≤ D ∧ 0 < b ∧ b ≤ D ∧ d = (a : ℚ) / b}

end GroupOptimization.DeltaModularIP.Shared.Display

end

/-! # Clearing one rational display

Number the rows and clear all entries by a common nonzero integer. Every
absolute full minor acquires the same positive integer multiplier, even
when the row type is empty.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Display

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

end GroupOptimization.DeltaModularIP.Shared.Display

/-! # A finite alphabet for full-minor magnitudes

The ratio of any two nonzero absolute full minors is a ratio of two
members of the normalized spectrum. A unit minor fixes the denominator
minor to use for every entry of the display.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Display

open Matrix Schur Cap

theorem ratio_finite (D : ℕ) : (ratio D).Finite := by
  let f : ℕ × ℕ → ℚ := fun p ↦ (p.1 : ℚ) / p.2
  refine (((Set.finite_Iic D).prod (Set.finite_Iic D)).image f).subset ?_
  rintro _ ⟨a,b,_,ha,_,hb,rfl⟩
  exact ⟨(a,b),⟨ha,hb⟩,rfl⟩

variable {r E : Type} [Fintype r] [DecidableEq r] [Fintype E] {M : Matrix r E ℚ}
variable {d e : ℚ} {D : ℕ}

theorem ratio_of_magnitudes (hd : d ∈ magnitudes M) (he : e ∈ magnitudes M) :
    ∃ a ∈ spectrum (space M), ∃ b ∈ spectrum (space M), d / e = (a : ℚ) / b := by
  obtain ⟨A,k,hk,hA,hs⟩ := exists_scaled (M := M) ⟨d,hd⟩
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hc : (content A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA.content_pos.ne'
  have pick (x : ℚ) (hx : x ∈ magnitudes M) :
      ∃ a ∈ spectrum (space M), (content A : ℚ) * a = k * x := by
    obtain ⟨I,hi⟩ := (hs x hx.1).mp hx
    have hne : magnitude A I ≠ 0 := by
      exact_mod_cast (hi.symm ▸ mul_ne_zero hkq hx.1 : (magnitude A I : ℚ) ≠ 0)
    rw [hA.spectrum_eq]
    exact ⟨_,⟨(normalized_ne_zero_iff A I).mpr hne,I,rfl⟩,by
      rw [← Nat.cast_mul,content_mul_normalized,hi]⟩
  obtain ⟨a,ha,h₁⟩ := pick d hd
  obtain ⟨b,hb,h₂⟩ := pick e he
  refine ⟨a,ha,b,hb,?_⟩
  rw [← mul_div_mul_left (a : ℚ) (b : ℚ) hc,h₁,h₂,mul_div_mul_left _ _ hkq]

theorem magnitudes_subset_ratio (h1 : 1 ∈ magnitudes M) (hD : AtMost (space M) D) :
    magnitudes M ⊆ ratio D := by
  intro d hd
  obtain ⟨a,ha,b,hb,he⟩ := ratio_of_magnitudes hd h1
  have h := atMost_iff_spectrum.mp hD
  exact ⟨a,b,pos_of_mem_spectrum ha,h a ha,pos_of_mem_spectrum hb,h b hb,by simpa using he⟩

theorem magnitudes_eq_one (h1 : 1 ∈ magnitudes M) (hD : AtMost (space M) 1) :
    magnitudes M = {1} := by
  refine Set.Subset.antisymm (fun d hd ↦ ?_) (Set.singleton_subset_iff.mpr h1)
  obtain ⟨a,b,ha,ha',hb,hb',rfl⟩ := magnitudes_subset_ratio h1 hD hd
  simp [show a = 1 by omega,show b = 1 by omega]

theorem unitFull_of_cap_one {p : ℕ} {A : Matrix (Fin p) E ℚ}
    (h1 : 1 ∈ magnitudes A) (hD : AtMost (space A) 1) : unitFull A := by
  intro I hI
  have h : |(A.submatrix id I).det| ∈ magnitudes A := ⟨abs_ne_zero.mpr hI,I,rfl⟩
  rw [magnitudes_eq_one h1 hD] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Display

/-! # Comparing full minors with unrelated index sets

The two common denominators may differ. After cross multiplication every
nonzero entry has a matching value on the other side. The gcds have the
same scale relation, so the normalized spectra coincide.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Display

open Matrix Schur Cap GroupConstrainedIP.MinorBounds

variable {r s E F : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
variable {M : Matrix r E ℚ} {N : Matrix s F ℚ} {n m k l : ℕ}
variable {A : Matrix (Fin n) E ℤ} {B : Matrix (Fin m) F ℤ}

theorem Scaled.match_minor (hA : Scaled M A k) (hB : Scaled N B l)
    (hk : k ≠ 0) (he : magnitudes M ⊆ magnitudes N)
    (I : Fin n → E) (hi : magnitude A I ≠ 0) :
    ∃ J, l * magnitude A I = k * magnitude B J := by
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  let d : ℚ := magnitude A I / (k : ℚ)
  have hd : d ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hi) hkq
  have ha : (magnitude A I : ℚ) = k * d := (mul_div_cancel₀ _ hkq).symm
  obtain ⟨J,hb⟩ := (hB d hd).mp (he ((hA d hd).mpr ⟨I,ha⟩))
  refine ⟨J,Nat.cast_injective (R := ℚ) ?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,ha,hb,mul_left_comm]

variable [Fintype E] [Fintype F]

theorem Scaled.content_dvd (hA : Scaled M A k) (hB : Scaled N B l)
    (hk : k ≠ 0) (he : magnitudes M ⊆ magnitudes N) :
    k * content B ∣ l * content A := by
  have h := (max_content_mono (f := fun I ↦ l * magnitude A I)
    (g := fun J ↦ k * magnitude B J)
    (fun I hi ↦ hA.match_minor hB hk he I (right_ne_zero_of_mul hi))).2
  simpa only [content,Finset.gcd_mul_left,normalize_eq] using h

theorem Scaled.spectrum_subset (hA : Scaled M A k) (hB : Scaled N B l)
    (hk : k ≠ 0) (hl : l ≠ 0) (he : magnitudes M = magnitudes N) :
    matrixSpectrum A ⊆ matrixSpectrum B := by
  have hc := Nat.dvd_antisymm (hA.content_dvd hB hk he.le) (hB.content_dvd hA hl he.ge)
  rintro _ ⟨hne,I,rfl⟩
  obtain ⟨J,hj⟩ := hA.match_minor hB hk he.le I ((normalized_ne_zero_iff A I).mp hne)
  refine ⟨hne,J,?_⟩
  rw [normalized,normalized,← Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hk),← hj,hc,
    Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hl)]

theorem spectrum_eq (he : magnitudes M = magnitudes N) (hne : (magnitudes M).Nonempty) :
    spectrum (space M) = spectrum (space N) := by
  obtain ⟨A,k,hk,hA,ha⟩ := exists_scaled hne
  obtain ⟨B,l,hl,hB,hb⟩ := exists_scaled (he ▸ hne : (magnitudes N).Nonempty)
  rw [hA.spectrum_eq,hB.spectrum_eq]
  exact Set.Subset.antisymm (ha.spectrum_subset hb hk hl he) (hb.spectrum_subset ha hl hk he.symm)

theorem rho_eq (he : magnitudes M = magnitudes N) (hne : (magnitudes M).Nonempty) :
    rho (space M) = rho (space N) := by
  rw [rho,rho,spectrum_eq he hne]

end GroupOptimization.DeltaModularIP.Shared.Display

/-! # Normalization and finite ratios in rational displays -/

namespace GroupOptimization.DeltaModularIP.Shared.Display

/-- Absolute full minors determine the spectrum on full-row-rank displays.
A unit minor fixes the scale, giving a finite set of possible magnitudes. -/
theorem invariance :
    open Schur Cap in
    (∀ {r s E F : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
        [Fintype E] [Fintype F] (M : Matrix r E ℚ) (N : Matrix s F ℚ),
        magnitudes M = magnitudes N → (magnitudes M).Nonempty →
        spectrum (space M) = spectrum (space N) ∧ rho (space M) = rho (space N)) ∧
      (∀ D, (ratio D).Finite) ∧
      (∀ {r E : Type} [Fintype r] [DecidableEq r] [Fintype E] (M : Matrix r E ℚ) (D : ℕ),
        1 ∈ magnitudes M → AtMost (space M) D → magnitudes M ⊆ ratio D) ∧
      (∀ {r E : Type} [Fintype r] [DecidableEq r] [Fintype E] (M : Matrix r E ℚ),
        1 ∈ magnitudes M → AtMost (space M) 1 → magnitudes M = {1}) :=
  ⟨fun _ _ he hn ↦ ⟨spectrum_eq he hn,rho_eq he hn⟩,ratio_finite,
    fun _ _ ↦ magnitudes_subset_ratio,fun _ ↦ magnitudes_eq_one⟩

end GroupOptimization.DeltaModularIP.Shared.Display
