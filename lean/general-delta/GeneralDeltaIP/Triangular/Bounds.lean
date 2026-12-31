import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Saturation.OddMinor
import GeneralDeltaIP.Triangular.Divisibility
import GeneralDeltaIP.Triangular.Length

/-!
# Logarithmic list bound for saturated binary reductions

An integral lift of a binary basis has odd content. Thus the full power
of two forced by the triangular tests survives normalization. Applying
this to a simultaneous presentation gives the bound used in the opening
of fact a590f58fcafc01a3, with no choice of an odd chart required.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Cap Saturation GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r k D : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {L : Submodule ℚ (ι → ℚ)}
  {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2} {I : Fin r → ι}

theorem Lifts.odd_content (h : Lifts A U) : ¬ 2 ∣ content A := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  exact fun he => hI (he.trans (content_dvd A I))

theorem Lifts.presents (h : Lifts A U) : Presents A (Cap.rowSpace A) := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  have hn : (A.submatrix id I).det ≠ 0 := by
    intro hz
    exact hI (by simp [magnitude, hz])
  refine ⟨(independent_iff_square (A.map (Int.castRingHom ℚ))ᵀ).mpr ⟨I, ?_⟩, rfl⟩
  rw [← transpose_submatrix, det_transpose]
  have he := Int.cast_ne_zero (α := ℚ) |>.mpr hn
  rw [Int.cast_det] at he
  exact he

theorem Lifts.modTwo_eq (h : Lifts A U) : modTwo (Cap.rowSpace A) = U :=
  (rowSpace_eq_modTwo_of_odd_content h.presents h.odd_content).symm.trans h.2

/-- Every triangular list forces a power of two in each adapted normalized
minor, even if the integral row basis itself is not saturated. -/
theorem IsList.pow_two_dvd_normalized (h : IsList A x t) (hl : Lifts A U)
    (ha : Adapted A x I) : 2 ^ k ∣ normalized A I :=
  Saturation.pow_two_dvd_normalized hl.odd_content _ (h.pow_two_dvd_magnitude ha)

/-- The unnormalized valuation bound and the normalized cap bound hold on
the very same choice of labels. -/
theorem IsList.exists_normalized (h : IsList A x t) (hl : Lifts A U) :
    ∃ I, Adapted A x I ∧ normalized A I ≠ 0 ∧ 2 ^ k ∣ normalized A I := by
  obtain ⟨I, ha⟩ := exists_adapted hl.presents x
  exact ⟨I, ha, (normalized_ne_zero_iff _ _).mpr (Int.natAbs_ne_zero.mpr ha.nonsingular),
    h.pow_two_dvd_normalized hl ha⟩

theorem IsList.le_log (h : IsList A x t) (hl : Lifts A U) (hp : Presents A L)
    (hc : AtMost L D) : k ≤ Nat.log 2 D := by
  obtain ⟨I, _, hn, hd⟩ := h.exists_normalized hl
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans (hp.atMost_iff.mp hc I))

theorem Lifts.maxLength_le_log (h : Lifts A U) (hp : Presents A L) (hc : AtMost L D) :
    maxLength A ≤ Nat.log 2 D := by
  obtain ⟨_, _, hl⟩ := exists_longest A
  exact hl.le_log h hp hc

/-- The upper bound for saturated binary reductions at cap `D`. -/
theorem tau_modTwo_le_log (h : AtMost L D) : tau (modTwo L) ≤ Nat.log 2 D := by
  obtain ⟨r, A, hp, hi, he⟩ := exists_simultaneous_presentation L
  have hl : Lifts A (modTwo L) := ⟨hi, he⟩
  exact hl.tau_le.trans (hl.maxLength_le_log hp h)

theorem tau_modTwo_le_log_rho (L : Submodule ℚ (ι → ℚ)) :
    tau (modTwo L) ≤ Nat.log 2 (rho L) :=
  tau_modTwo_le_log (rho_le_iff.mp le_rfl)

end GroupOptimization.GeneralDeltaIP.Triangular
