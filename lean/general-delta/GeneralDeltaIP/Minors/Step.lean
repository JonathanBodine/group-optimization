import GeneralDeltaIP.Saturation.Descent
import GeneralDeltaIP.Regularity.Closure

/-! # Distance paid for by the decrease of normalized cap

The extra factor in the projection–section inequality bounds the discrepancy
between taking a minor before reduction and taking it after reduction. We
retain the cap of the smaller space to allow iteration without multiplying
the error by the number of steps.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Cap Module

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S]

theorem distance_modTwo_sectionSpace :
    distance (modTwo (sectionSpace L S)) (sectionSpace (modTwo L) S) =
      finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ) := by
  rw [distance_of_le (modTwo_sectionSpace_le L S),finrank_modTwo,
    sectionSpace_gain_eq_project_loss]

theorem distance_modTwo_project :
    distance (modTwo (project L S)) (project (modTwo L) S) =
      finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) := by
  rw [distance_comm,distance_of_le (project_modTwo_le L S),finrank_modTwo]

theorem sectionSpace_distance_mul_cap :
    2 ^ distance (modTwo (sectionSpace L S)) (sectionSpace (modTwo L) S) *
      rho (sectionSpace L S) ≤ rho L := by
  classical
  rw [distance_modTwo_sectionSpace]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (rho_pos _))).trans
    (rank_loss_pow_mul_rho_project_mul_section_le L S)

theorem project_distance_mul_cap :
    2 ^ distance (modTwo (project L S)) (project (modTwo L) S) *
      rho (project L S) ≤ rho L := by
  have h := sectionSpace_distance_mul_cap (dual L) S
  rwa [← dual_project,modTwo_dual,modTwo_dual,← dual_project,distance_dual,
    rho_dual,rho_dual] at h

/-- The input distance need not be zero. This permits the same estimate at
each stage of a rational and binary minor sequence. -/
theorem step_distance_mul_cap {κ : Type} [Fintype κ]
    (N : Submodule (ZMod 2) (ι → ZMod 2)) (M : Submodule ℚ (κ → ℚ))
    (f : Submodule (ZMod 2) (ι → ZMod 2) → Submodule (ZMod 2) (κ → ZMod 2))
    (hf : distance (f (modTwo L)) (f N) ≤ distance (modTwo L) N)
    (h : 2 ^ distance (modTwo M) (f (modTwo L)) * rho M ≤ rho L) :
    2 ^ distance (modTwo M) (f N) * rho M ≤ 2 ^ distance (modTwo L) N * rho L := by
  have ht := (distance_triangle (modTwo M) (f (modTwo L)) (f N)).trans
    (Nat.add_le_add_left hf _)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)).trans
  rw [pow_add,mul_comm (2 ^ distance (modTwo M) (f (modTwo L))),mul_assoc]
  exact Nat.mul_le_mul_left _ h

end GroupOptimization.GeneralDeltaIP
