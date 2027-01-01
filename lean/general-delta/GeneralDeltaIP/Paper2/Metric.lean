import GeneralDeltaChallenges.Paper2Metric
import GeneralDeltaIP.FlagDual.Results
import GeneralDeltaIP.FlagLipschitz.Results
import GeneralDeltaIP.Sum.Distance
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Restore.Deficit
import GeneralDeltaIP.Spectral.Basic
import GeneralDeltaIP.Paper3.Valuation

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Binary Cap Saturation Module

theorem metricLaws : MetricLaws := by
  intro K E F _ _ _ U V W R S g
  refine ⟨distance_triangle U V W, codimSum_triangle U V W, distance_dual _ _, ?_,
    distance_directSum_le _ _ _ _, ?_, distance_map_le U V g,
    Nat.add_le_add (deficit_map_le U V g) (deficit_map_le V U g),
    distance_inf_le U V W,
    Nat.add_le_add (deficit_inf_le U V W) (deficit_inf_le V U W)⟩
  · have := finrank_add_finrank_dual U
    have := finrank_add_finrank_dual V
    have := finrank_dual_inf_dual U V
    have := codimSum_add_twice_finrank_inf (dual U) (dual V)
    have := codimSum_add_twice_finrank_inf U V
    omega
  · have hi : directSum U R ⊓ directSum V S = directSum (U ⊓ V) (R ⊓ S) := by
      ext x
      simp only [Submodule.mem_inf, mem_directSum]
      tauto
    have h := codimSum_add_twice_finrank_inf (directSum U R) (directSum V S)
    rw [hi, Binary.finrank_directSum, Binary.finrank_directSum, Binary.finrank_directSum] at h
    have := codimSum_add_twice_finrank_inf U V
    have := codimSum_add_twice_finrank_inf R S
    omega

theorem flagStability : FlagStability := by
  intro E _ U V
  refine ⟨regularDistance_dual U, Flag.dual_eq U, ?_, codimSum_le_twice_distance U V⟩
  have := Flag.lipschitz U V
  have hv := Flag.lipschitz V U
  rw [codimSum_comm] at hv
  rw [abs_le]
  omega

theorem saturatedDuality : SaturatedDuality := by
  intro E _ L
  exact ⟨fun _ h ↦ h.rho_eq, finrank_modTwo L, modTwo_dual L, rho_dual L,
    rho_eq_one_iff_hasTUBasis⟩

theorem metricAndValuation : MetricAndValuation :=
  ⟨metricLaws, flagStability, saturatedDuality, S3.valuationLaws, S3.valuationDrop⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
