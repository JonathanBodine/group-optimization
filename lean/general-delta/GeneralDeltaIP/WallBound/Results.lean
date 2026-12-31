import GeneralDeltaChallenges.WallSteps
import GeneralDeltaIP.PruneGrid.Results
import GeneralDeltaIP.GridMain.Results
import GeneralDeltaIP.GridOpp.Results
import GeneralDeltaIP.Triangular.Bounds
import GeneralDeltaIP.Width.Balanced

/-! # A bounded distance when no regular grid projection exists -/

namespace GroupOptimization.GeneralDeltaIP.Wall

open Binary Cap Saturation Triangular Module

/-- The cap bounds the triangular length, so a large enough grid minor
would survive in a regular projection. Excluding that grid bounds the
width, and control then bounds the entire ground set. -/
theorem patchBound : PatchBound := by
  rintro D p g ⟨large,_,mono,pos⟩ n
  obtain ⟨m,retain⟩ := Prune.regularGrid (Nat.log 2 D) n
  obtain ⟨w,width⟩ := Grid.excludedBound D (by omega) (max m 3) (le_max_right _ _)
  refine ⟨3 * g w,?_⟩
  rintro E _ L ⟨cap,control,_,_⟩ missing
  have short : tau (modTwo L) ≤ Nat.log 2 D :=
    (tau_modTwo_le_log_rho L).trans (Nat.log_mono_right cap)
  have bound : branchWidth (modTwo L) ≤ w := by
    apply width L cap
    intro grid
    exact missing (retain _ short (grid.trans (Grid.gradient_minor (le_max_left _ _))))
  have labels := card_le_three_mul_of_controlled _ g mono pos control
  refine (regularDistance_le_finrank (modTwo L)).trans
    (le_trans ?_ (labels.trans (Nat.mul_le_mul_left _ (mono bound))))
  rw [Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
  exact (modTwo L).finrank_le

end GroupOptimization.GeneralDeltaIP.Wall
