import GeneralDeltaIP.Cap.Invariance

/-!
# The cap bound, its maximum and the input promise

The existential bound may be checked in any integral presentation. Its
numerical value agrees with the height of the corresponding real column
space in Paper II. For an input matrix the unnormalized minor promise
bounds the cap of its column space.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Finset Module
open GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r D E : ℕ}
variable {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

theorem spectrum_finite (L : Submodule ℚ (ι → ℚ)) : (spectrum L).Finite := by
  obtain ⟨A, hA⟩ := exists_presentation L
  rw [hA.spectrum_eq]
  exact (Set.finite_range (normalized A)).subset fun _ hd ↦ hd.2

theorem spectrum_nonempty (L : Submodule ℚ (ι → ℚ)) : (spectrum L).Nonempty := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨I, hI⟩ := hA.exists_ne_zero
  rw [hA.spectrum_eq]
  exact ⟨_, (normalized_ne_zero_iff A I).mpr hI, I, rfl⟩

theorem rho_mem_spectrum (L : Submodule ℚ (ι → ℚ)) : rho L ∈ spectrum L :=
  Nat.sSup_mem (spectrum_nonempty L) (spectrum_finite L).bddAbove

theorem pos_of_mem_spectrum {d : ℕ} (h : d ∈ spectrum L) : 0 < d := by
  obtain ⟨_, _, _, hd⟩ := h
  exact Nat.pos_of_ne_zero hd.1

theorem rho_pos (L : Submodule ℚ (ι → ℚ)) : 0 < rho L :=
  pos_of_mem_spectrum (rho_mem_spectrum L)

theorem atMost_iff_spectrum : AtMost L D ↔ ∀ d ∈ spectrum L, d ≤ D := by
  constructor
  · rintro ⟨_, A, hA, hb⟩
    rw [hA.spectrum_eq]
    rintro _ ⟨_, I, rfl⟩
    exact hb I
  · intro h
    obtain ⟨A, hA⟩ := exists_presentation L
    refine ⟨_, A, hA, fun I ↦ ?_⟩
    by_cases hz : normalized A I = 0
    · exact hz.trans_le (Nat.zero_le _)
    · exact h _ ⟨_, A, hA, hz, I, rfl⟩

theorem rho_le_iff : rho L ≤ D ↔ AtMost L D := by
  rw [atMost_iff_spectrum]
  exact ⟨fun h _ hd ↦ (le_csSup (spectrum_finite L).bddAbove hd).trans h,
    fun h ↦ h _ (rho_mem_spectrum L)⟩

theorem AtMost.mono (h : AtMost L D) (hd : D ≤ E) : AtMost L E :=
  rho_le_iff.mp ((rho_le_iff.mpr h).trans hd)

theorem AtMost.pos (h : AtMost L D) : 0 < D :=
  (rho_pos L).trans_le (rho_le_iff.mpr h)

theorem Presents.atMost_iff (hA : Presents A L) :
    AtMost L D ↔ ∀ I, normalized A I ≤ D := by
  constructor
  · intro h I
    by_cases hz : normalized A I = 0
    · exact hz.trans_le (Nat.zero_le _)
    · exact atMost_iff_spectrum.mp h _ ⟨_, A, hA, hz, I, rfl⟩
  · exact fun hb ↦ ⟨_, A, hA, hb⟩

theorem Presents.rho_eq (hA : Presents A L) :
    rho L = univ.sup (magnitude A) / content A := by
  obtain ⟨I, _⟩ := hA.exists_ne_zero
  obtain ⟨J, _, hJ⟩ := Finset.exists_mem_eq_sup univ ⟨I, mem_univ I⟩ (magnitude A)
  apply le_antisymm
  · rw [rho_le_iff, hA.atMost_iff]
    exact fun K ↦ Nat.div_le_div_right (Finset.le_sup (f := magnitude A) (mem_univ K))
  · rw [hJ]
    exact hA.atMost_iff.mp (rho_le_iff.mp le_rfl) J

/-- Agreement with the real height of the same integral basis from Paper II. -/
theorem Presents.rho_eq_mu (hA : Presents A L) :
    rho L = Circuits.μ (Circuits.columns Aᵀ) := by
  have hf : Full Aᵀ := by
    obtain ⟨I, hI⟩ := hA.exists_ne_zero
    rw [magnitude_eq_magn] at hI
    exact full_iff.mpr ⟨I, Int.natAbs_ne_zero.mp hI⟩
  rw [hf.mu_eq, hA.rho_eq, content, height, normalizedMax,
    show magnitude A = magn Aᵀ from funext (magnitude_eq_magn A)]

@[simp] theorem normalized_zero_rows (A : Matrix (Fin 0) ι ℤ) (I : Fin 0 → ι) :
    normalized A I = 1 := by
  simp [normalized, content, magnitude, det_fin_zero]

@[simp] theorem spectrum_bot : spectrum (⊥ : Submodule ℚ (ι → ℚ)) = {1} := by
  have ex := exists_presentation (⊥ : Submodule ℚ (ι → ℚ))
  rw [finrank_bot] at ex
  obtain ⟨A, hA⟩ := ex
  rw [hA.spectrum_eq]
  ext d
  constructor
  · rintro ⟨_, I, rfl⟩
    exact normalized_zero_rows A I
  · rintro (rfl : d = 1)
    exact ⟨one_ne_zero, Fin.elim0, normalized_zero_rows A _⟩

@[simp] theorem rho_bot : rho (⊥ : Submodule ℚ (ι → ℚ)) = 1 := by
  rw [rho, spectrum_bot, csSup_singleton]

@[simp] theorem atMost_bot_iff : AtMost (⊥ : Submodule ℚ (ι → ℚ)) D ↔ 1 ≤ D := by
  rw [← rho_le_iff, rho_bot]

omit [Fintype ι] in
theorem presents_transpose (A : Matrix ι (Fin r) ℤ)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r) :
    Presents Aᵀ (rowSpace Aᵀ) := by
  refine ⟨?_, rfl⟩
  rw [transpose_map, row_transpose, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, ← rank_eq_finrank_span_cols, hr, Fintype.card_fin]

theorem atMost_transpose (A : Matrix ι (Fin r) ℤ)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r)
    (h : ∀ I : Fin r → ι, (A.submatrix I id).det.natAbs ≤ D) :
    AtMost (rowSpace Aᵀ) D := by
  rw [(presents_transpose A hr).atMost_iff]
  intro I
  apply (Nat.div_le_self _ _).trans
  rw [magnitude, ← transpose_submatrix, det_transpose]
  exact h I

end GroupOptimization.GeneralDeltaIP.Cap
