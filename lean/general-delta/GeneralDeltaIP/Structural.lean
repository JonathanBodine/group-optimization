import GeneralDeltaChallenges.Structural
import GeneralDeltaIP.Minors.Descent
import GeneralDeltaIP.Triangular.Minor
import GeneralDeltaIP.Triangular.Regularity

/-! # Independent endpoints for the structural lemmas -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Cap

theorem duality : Duality :=
  fun L ↦ ⟨spectrum_dual L,finrank_modTwo L,modTwo_dual L⟩

theorem cutDescent : CutDescent :=
  fun L S ↦ ⟨project_modTwo_le L Sᶜ,modTwo_sectionSpace_le L S,
    rank_loss_le_log_rho L Sᶜ,spectrum_cut_with_rank_loss L S,
    rank_loss_pow_mul_rho_project_mul_section_le L S⟩

theorem minorComparison : MinorComparison :=
  fun _ _ _ h ↦ ⟨h.distance_mul_cap,h.rational.d₂_add_log_le⟩

theorem regularLifts : RegularLifts := fun _ ↦ regular_iff_lift

theorem triangularBound : TriangularBound :=
  fun _ _ h ↦ Triangular.tau_modTwo_le_log h

theorem triangularMinors : TriangularMinors :=
  fun _ V h ↦ ⟨Triangular.tau_minor_le h,Triangular.tau_dual V,
    Triangular.tau_eq_zero_iff⟩

end GroupOptimization.GeneralDeltaIP
