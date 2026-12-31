import GeneralDeltaIP.Display.Clearing

/-! # Comparing full minors with unrelated index sets

The two common denominators may differ. After cross multiplication every
nonzero entry has a matching value on the other side. The gcds have the
same scale relation, so the normalized spectra coincide.
-/

namespace GroupOptimization.GeneralDeltaIP.Display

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

end GroupOptimization.GeneralDeltaIP.Display
