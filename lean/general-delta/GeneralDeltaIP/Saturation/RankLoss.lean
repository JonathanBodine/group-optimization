import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Saturation.Extension
import GeneralDeltaIP.Saturation.Minors
import GeneralDeltaIP.Saturation.Presentation

/-!
# Binary rank loss is bounded by the logarithm of the cap

We prove the rank-loss assertion of fact e001c5d5dcba9a11. In fact some
nonzero normalized minor is divisible by two to the power of the entire
loss. This includes rank zero and does not require constructing a chart.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

omit [Fintype ι] in
/-- Restricting all rows still presents the projection if it has full rank. -/
theorem presents_project_of_full_rank (hA : Presents A L) (S : Set ι)
    (hS : finrank ℚ (project L S) = finrank ℚ L) :
    Presents (A.submatrix id (fun i : S => i.val)) (project L S) := by
  classical
  have he : rowSpace (A.submatrix id (fun i : S => i.val)) = project L S := by
    rw [project, ← hA.2, rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨?_, he⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact (he ▸ hS.trans hA.dim).symm

/-- A projected square minor has at least the divisibility forced by its
binary rank deficit, independently of whether the rational projection is full. -/
theorem pow_two_dvd_project_magnitude (hA : Presents A L) (S : Set ι)
    (I : Fin r → S) {d : ℕ} (hd : d + finrank (ZMod 2) (project (modTwo L) S) ≤ r) :
    2 ^ d ∣ magnitude A (fun i => (I i).val) := by
  classical
  let F := LinearMap.funLeft (ZMod 2) (ZMod 2) I
  let U := (project (modTwo L) S).map F
  let B := A.submatrix id (fun i => (I i).val)
  have h (i : Fin r) : (fun j => (B i j : ZMod 2)) ∈ U := by
    have hi : (fun j => (A i j : ℚ)) ∈ L := by
      rw [← hA.2]
      exact subset_span ⟨i, rfl⟩
    have hm : (fun j => (A i j : ZMod 2)) ∈ modTwo L := mem_modTwo.mpr ⟨A i, hi, rfl⟩
    exact mem_map_of_mem (f := F) (mem_project.mpr ⟨_, hm, rfl⟩)
  have hu : d + finrank (ZMod 2) U ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_left (Submodule.finrank_map_le F _) _).trans hd
  simpa [magnitude, B] using Int.natAbs_dvd_natAbs.mpr (pow_two_dvd_det B U h hu)

/-- At least one nonzero primitive coordinate carries the entire loss. -/
theorem exists_spectrum_multiple_of_rank_loss_pow (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    ∃ n ∈ spectrum L,
      2 ^ (finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S)) ∣ n := by
  classical
  obtain ⟨T, _, ht, hl⟩ := exists_full_rank_projection L S
  obtain ⟨r, A, hA, hc⟩ := exists_presentation_odd_content L
  obtain ⟨I, hI⟩ := (presents_project_of_full_rank hA T ht).exists_ne_zero
  let J : Fin r → ι := fun i => (I i).val
  refine ⟨normalized A J, ⟨r, A, hA, (normalized_ne_zero_iff A J).mpr hI, J, rfl⟩, ?_⟩
  apply pow_two_dvd_normalized hc
  apply pow_two_dvd_project_magnitude hA T I
  have := finrank_project_modTwo_le L T
  have := hA.dim
  omega

theorem rank_loss_le_log_rho (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤ Nat.log 2 (rho L) := by
  obtain ⟨n, hn, hd⟩ := exists_spectrum_multiple_of_rank_loss_pow L S
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.le_of_dvd (pos_of_mem_spectrum hn) hd).trans (le_csSup (spectrum_finite L).bddAbove hn))

theorem rank_loss_le_log_of_atMost {D : ℕ} (h : AtMost L D) (S : Set ι) :
    finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤ Nat.log 2 D :=
  (rank_loss_le_log_rho L S).trans (Nat.log_mono_right (rho_le_iff.mpr h))

theorem project_modTwo_of_atMost_one (h : AtMost L 1) (S : Set ι) :
    project (modTwo L) S = modTwo (project L S) := by
  rw [project_modTwo_eq_iff]
  have hl := rank_loss_le_log_of_atMost h S
  rw [Nat.log_one_right] at hl
  exact le_antisymm (finrank_project_modTwo_le L S)
    (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hl))

theorem modTwo_sectionSpace_of_atMost_one (h : AtMost L 1) (S : Set ι) :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S :=
  (modTwo_sectionSpace_eq_iff L S).mpr (project_modTwo_of_atMost_one h Sᶜ)

end GroupOptimization.GeneralDeltaIP.Saturation
