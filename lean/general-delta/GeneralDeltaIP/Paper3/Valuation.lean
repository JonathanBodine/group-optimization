import GeneralDeltaChallenges.Paper3Valuation
import GeneralDeltaIP.Structural
import GeneralDeltaIP.Spectral.Card

/-!
# Proof of the valuation assertions of Proposition 2.3

Work with the existing primitive minor spectrum. Its common gcd is one.
The multiplier in the minor product formula is divisible by two to the
whole projected rank loss, so the two maximum valuations add across a cut.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Module Triangular

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

theorem attained (L : Submodule ℚ (ι → ℚ)) :
    ∃ d ∈ spectrum L, padicValNat 2 d = nu L :=
  Nat.sSup_mem ((spectrum_nonempty L).image _) ((spectrum_finite L).image _).bddAbove

theorem val_le_nu {d : ℕ} (hd : d ∈ spectrum L) : padicValNat 2 d ≤ nu L :=
  le_csSup ((spectrum_finite L).image _).bddAbove ⟨d, hd, rfl⟩

theorem pow_dvd_val {k n : ℕ} (hn : n ≠ 0) :
    2 ^ k ∣ n ↔ k ≤ padicValNat 2 n := by
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) hn]

theorem exists_multiple (L : Submodule ℚ (ι → ℚ)) :
    ∃ d ∈ spectrum L, 2 ^ nu L ∣ d := by
  obtain ⟨d, hd, he⟩ := attained L
  exact ⟨d, hd, (pow_dvd_val (pos_of_mem_spectrum hd).ne').mpr he.ge⟩

theorem le_nu {k d : ℕ} (hd : d ∈ spectrum L) (h : 2 ^ k ∣ d) : k ≤ nu L :=
  ((pow_dvd_val (pos_of_mem_spectrum hd).ne').mp h).trans (val_le_nu hd)

theorem nu_log (L : Submodule ℚ (ι → ℚ)) : nu L ≤ Nat.log 2 (rho L) := by
  obtain ⟨d, hd, hv⟩ := exists_multiple L
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_of_dvd (pos_of_mem_spectrum hd) hv).trans
    (le_csSup (spectrum_finite L).bddAbove hd))

theorem nu_dual (L : Submodule ℚ (ι → ℚ)) : nu (dual L) = nu L := by
  rw [nu, spectrum_dual, nu]

theorem exists_val_zero (L : Submodule ℚ (ι → ℚ)) :
    ∃ d ∈ spectrum L, padicValNat 2 d = 0 := by
  by_contra! hn
  have : 2 = 1 := eq_one_of_dvd_spectrum (L := L) fun d hd ↦ by
    have h := (pow_dvd_val (k := 1) (pos_of_mem_spectrum hd).ne').mpr
      (Nat.one_le_iff_ne_zero.mpr (hn d hd))
    simpa using h
  contradiction

theorem val_membership {r : ℕ} {H : Matrix (Fin r) ι ℤ} (h : Presents H L) (v : ℕ) :
    v ∈ values H ↔ ∃ d ∈ spectrum L, padicValNat 2 (content H) + padicValNat 2 d = v := by
  have eq (I : Fin r → ι) (hi : normalized H I ≠ 0) :
      padicValNat 2 (content H) + padicValNat 2 (normalized H I) =
      padicValNat 2 (magnitude H I) := by
    simp only [Nat.padicValNat_def]
    rw [← Nat.multiplicity_mul h.content_pos.ne' hi, content_mul_normalized]
  rw [h.spectrum_eq]
  constructor
  · rintro ⟨I, hi, rfl⟩
    have hn := (normalized_ne_zero_iff _ _).mpr hi
    exact ⟨_, ⟨hn, I, rfl⟩, eq I hn⟩
  · rintro ⟨_, ⟨hd, I, rfl⟩, rfl⟩
    exact ⟨I, (normalized_ne_zero_iff _ _).mp hd, (eq I hd).symm⟩

theorem nu_basis {r : ℕ} {H : Matrix (Fin r) ι ℤ} (h : Presents H L) :
    nu L = sSup (values H) - sInf (values H) := by
  let a := padicValNat 2 (content H)
  have hi : IsGreatest (values H) (a + nu L) := by
    obtain ⟨d, hd, he⟩ := attained L
    refine ⟨(val_membership h _).mpr ⟨d, hd, by rw [he]⟩, ?_⟩
    intro v hv
    obtain ⟨d', hd', rfl⟩ := (val_membership h _).mp hv
    exact Nat.add_le_add_left (val_le_nu hd') _
  have lo : IsLeast (values H) a := by
    obtain ⟨d, hd, he⟩ := exists_val_zero L
    refine ⟨(val_membership h _).mpr ⟨d, hd, by rw [he, Nat.add_zero]⟩, ?_⟩
    intro v hv
    obtain ⟨d', _, rfl⟩ := (val_membership h _).mp hv
    exact Nat.le_add_right _ _
  rw [hi.csSup_eq, lo.csInf_eq, Nat.add_sub_cancel_left]

/-- The existing triangular lifting certificate detects an even primitive
minor whenever the binary space is nonregular. -/
theorem tau_le_nu (L : Submodule ℚ (ι → ℚ)) : tau (modTwo L) ≤ nu L := by
  obtain ⟨r, A, hp, hi, he⟩ := exists_simultaneous_presentation L
  have hl : Lifts A (modTwo L) := ⟨hi, he⟩
  refine hl.tau_le.trans ?_
  obtain ⟨_, _, ht⟩ := exists_longest A
  obtain ⟨I, _, hn, hd⟩ := ht.exists_normalized hl
  exact le_nu ⟨r, A, hp, hn, I, rfl⟩ hd

theorem regular_of_nu_zero (h : nu L = 0) : Regular (modTwo L) :=
  tau_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((tau_le_nu L).trans h.le))

theorem valuationLaws : ValuationLaws :=
  fun L ↦ ⟨fun _ h ↦ nu_basis h, nu_log L, nu_dual L, regular_of_nu_zero⟩

theorem drop_complement (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    nu (project L Sᶜ) + nu (sectionSpace L S) + rankLoss L Sᶜ ≤ nu L := by
  obtain ⟨m, _, hm, h⟩ := spectrum_cut_with_rank_loss L S
  obtain ⟨x, hx, dx⟩ := exists_multiple (project L Sᶜ)
  obtain ⟨y, hy, dy⟩ := exists_multiple (sectionSpace L S)
  apply le_nu (h x hx y hy)
  rw [Nat.add_comm _ (rankLoss L Sᶜ), ← Nat.add_assoc, pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul hm dx) dy

theorem drop (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    nu (project L S) + nu (sectionSpace L Sᶜ) + rankLoss L S ≤ nu L := by
  suffices ∀ T : Set ι, ∀ [Fintype T], Tᶜ = S →
      nu (project L S) + nu (sectionSpace L T) + rankLoss L S ≤ nu L from
    this Sᶜ (compl_compl S)
  intro T _ h
  subst S
  exact drop_complement L T

theorem valuationDrop : ValuationDrop := by
  intro E _ L S _ _
  refine ⟨project_modTwo_le L S, modTwo_sectionSpace_le L Sᶜ, ?_, ?_, drop L S⟩
  · rw [finrank_modTwo, rankLoss, Nat.add_sub_of_le (finrank_project_modTwo_le L S)]
  · have h := finrank_sectionSpace_add_finrank_project L Sᶜ
    have h' := finrank_sectionSpace_add_finrank_project (modTwo L) Sᶜ
    rw [compl_compl] at h
    rw [compl_compl, finrank_modTwo] at h'
    rw [finrank_modTwo, rankLoss]
    have := finrank_project_modTwo_le L S
    omega

end GroupOptimization.GeneralDeltaIP.Paper.S3
