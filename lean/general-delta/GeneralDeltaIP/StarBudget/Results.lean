import GeneralDeltaChallenges.StarRepair
import GeneralDeltaIP.Descent.Cap
import GeneralDeltaIP.Cost.Cut
import GeneralDeltaIP.Saturation.RankLoss

/-! # A decreasing budget for unclean sections -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Binary Cap Saturation Relations

private theorem weight_lt {E : Type} [Fintype E] {L : Submodule ℚ (E → ℚ)}
    {W : Space E} {D c : ℕ} (bound : rho L ≤ D)
    (small : codimSum (modTwo L) W < c) : weight L W c < D * c := by
  have pos := rho_pos L
  calc
    weight L W c < (rho L - 1) * c + c := Nat.add_lt_add_left small _
    _ = rho L * c := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
    _ ≤ D * c := Nat.mul_le_mul_right _ bound

theorem spending : Spending := by
  classical
  intro E _ D k L W cap close S
  suffices small : codimSum (modTwo (project L S)) (project W S) < budget D k from
    ⟨small,weight_lt ((rho_project_le L S).trans cap) small⟩
  have cost := codimSum_triangle (modTwo (project L S)) (project (modTwo L) S) (project W S)
  rw [codimSum_comm (modTwo (project L S)) (project (modTwo L) S),
    codimSum_of_le (project_modTwo_le L S),
    finrank_modTwo] at cost
  have loss := (rank_loss_le_log_rho L S).trans (Nat.log_mono_right cap)
  have near := (distance_project_le _ _ S).trans close
  have twice := codimSum_le_twice_distance (project (modTwo L) S) (project W S)
  unfold budget
  omega

theorem improve : Improve := by
  classical
  intro E _ c L W S small bad
  rcases (rho_project_le L Sᶜ).eq_or_lt with eq|lt
  · have one : rho (sectionSpace L S) = 1 := by
      have cap := rho_project_mul_section_le L S
      rw [eq] at cap
      exact le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using cap) (rho_pos L)) (rho_pos _)
    have same := (project_of_rho_eq L Sᶜ eq).1
    have nonzero : 0 < codimSum (sectionSpace (modTwo L) S) (sectionSpace W S) := by
      by_contra! zero
      have equal := (distance_eq_zero_iff _ _).mp
        (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans zero))
      exact bad ⟨one,((modTwo_sectionSpace_eq_iff L S).mpr same).trans equal⟩
    have cut := codimSum_section_project_le (modTwo L) W S
    rw [weight,weight,eq,← same]
    exact Nat.add_lt_add_left (by omega) _
  exact (weight_lt (show rho (project L Sᶜ) ≤ rho L - 1 by omega) small).trans_le
    (Nat.le_add_right _ _)

end GroupOptimization.GeneralDeltaIP.StarRepair
