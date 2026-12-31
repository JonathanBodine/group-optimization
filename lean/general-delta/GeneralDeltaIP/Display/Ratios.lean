import GeneralDeltaIP.Display.Clearing

/-! # A finite alphabet for full-minor magnitudes

The ratio of any two nonzero absolute full minors is a ratio of two
members of the normalized spectrum. A unit minor fixes the denominator
minor to use for every entry of the display.
-/

namespace GroupOptimization.GeneralDeltaIP.Display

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

end GroupOptimization.GeneralDeltaIP.Display
