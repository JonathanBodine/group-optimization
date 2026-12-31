import GeneralDeltaIP.Minors.Basic
import GeneralDeltaIP.Minors.Step

/-! # Uniform discrepancy between corresponding rational and binary minors -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Cap

variable {ι κ : Type} [e : Fintype ι] [f : Fintype κ] {L : Submodule ℚ (ι → ℚ)}
  {M : Submodule ℚ (κ → ℚ)} {N : Submodule (ZMod 2) (κ → ZMod 2)} {D : ℕ}

namespace PairedMinor

/-- A single multiplicative bound holds for any number of interleaved
projections and sections, with no restriction on their ranks. -/
theorem distance_mul_cap (h : PairedMinor L M N) :
    2 ^ distance (modTwo M) N * rho M ≤ rho L := by
  revert f
  induction h with
  | refl =>
    intro f
    obtain rfl := Subsingleton.elim f e
    simp
  | @project κ M N h S ih =>
    intro f
    have := h.rational.finite
    let := Fintype.ofFinite κ
    exact (step_distance_mul_cap M N (Binary.project M S) (fun X ↦ Binary.project X S)
      (distance_project_le _ _ _) (project_distance_mul_cap M S)).trans ih
  | @sectionSpace κ M N h S ih =>
    intro f
    have := h.rational.finite
    let := Fintype.ofFinite κ
    exact (step_distance_mul_cap M N (Binary.sectionSpace M S) (fun X ↦ Binary.sectionSpace X S)
      (distance_sectionSpace_le _ _ _) (sectionSpace_distance_mul_cap M S)).trans ih

/-- The logarithmic bound keeps track of the residual cap. -/
theorem distance_add_log (h : PairedMinor L M N) :
    distance (modTwo M) N + Nat.log 2 (rho M) ≤ Nat.log 2 (rho L) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (rho_pos M).ne')).trans h.distance_mul_cap

theorem distance_le_log (h : PairedMinor L M N) (hL : Cap.AtMost L D) :
    distance (modTwo M) N ≤ Nat.log 2 D :=
  (Nat.le_add_right _ _).trans (h.distance_add_log.trans
    (Nat.log_mono_right (rho_le_iff.mpr hL)))

/-- Transfer a comparison in either direction, paying only for rank lost
since the start of the sequence. -/
theorem comparison (h : PairedMinor L M N) :
    d₂ M + Nat.log 2 (rho M) ≤ regularDistance N + Nat.log 2 (rho L) ∧
    regularDistance N + Nat.log 2 (rho M) ≤ d₂ M + Nat.log 2 (rho L) := by
  have h₁ := regularDistance_triangle (modTwo M) N
  have h₂ := regularDistance_triangle N (modTwo M)
  rw [distance_comm] at h₂
  have := h.distance_add_log
  unfold d₂
  omega

end PairedMinor

namespace Minor

theorem rho_le (h : Minor L M) : rho M ≤ rho L := by
  obtain ⟨N,g⟩ := h.pair_rational
  exact (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)).trans g.distance_mul_cap

theorem atMost (h : Minor L M) (hL : Cap.AtMost L D) : Cap.AtMost M D :=
  rho_le_iff.mp (h.rho_le.trans (rho_le_iff.mpr hL))

theorem d₂_add_log_le (h : Minor L M) :
    d₂ M + Nat.log 2 (rho M) ≤ d₂ L + Nat.log 2 (rho L) := by
  obtain ⟨N,g⟩ := h.pair_rational
  exact g.comparison.1.trans (Nat.add_le_add_right g.binary.regularDistance_le _)

theorem d₂_le (h : Minor L M) (hL : Cap.AtMost L D) : d₂ M ≤ d₂ L + Nat.log 2 D :=
  (Nat.le_add_right _ _).trans (h.d₂_add_log_le.trans
    (Nat.add_le_add_left (Nat.log_mono_right (rho_le_iff.mpr hL)) _))

end Minor

end GroupOptimization.GeneralDeltaIP
