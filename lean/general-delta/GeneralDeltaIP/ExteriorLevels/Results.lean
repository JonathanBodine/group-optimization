import GeneralDeltaChallenges.ExteriorLevels
import GeneralDeltaIP.ExteriorApex.Results
import GeneralDeltaIP.ExteriorInspect.Results
import GeneralDeltaIP.ExteriorCost.Results
import GeneralDeltaIP.InterpolationChart.Results
import GeneralDeltaIP.RepairCoeffs.Results
import GeneralDeltaIP.RepairCorrection.Results
import GeneralDeltaIP.RepairUniform.Results

/-! # From bounded apex observations to a uniform repair -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Binary Relations PairRepair Interpolation
open scoped Classical

theorem levelTables : LevelTables := by
  intro E M _ _ T a e free tests
  obtain ⟨_, _, faithful⟩ := coeffBasics T Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at faithful
  obtain ⟨H, eq, _⟩ :=
    mapCorrection ⊥ 0 (dual T) (dual T) _ le_rfl le_rfl (faithful free)
  rw [eq, chartTable]
  intro D base v rows
  by_contra fail
  obtain ⟨R, sub, small, C, few, bad⟩ := levelSample a (H ∘ v) D (12*e) fail
  have inside : Set.range (Subtype.val : R → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact sub i.property
  have size : Fintype.card R ≤ levelRows e := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact small
  have fixed := tests D base Subtype.val Subtype.val_injective inside size C few
  rw [inspectLevel T _ H D v Subtype.val (merge a C) eq rows inside] at fixed
  exact bad (vertexCost _ e fixed)

theorem levelBound : LevelBound := by
  intro e
  refine ⟨repairCost (3*(12*e+1)), ?_⟩
  intro E M _ _ T a shift free tests
  obtain ⟨_, even, faithful⟩ := coeffBasics T Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at even faithful
  exact tableRepair (dual T) _ (faithful free) (even shift) (levelTables T a e free tests)

end GroupOptimization.GeneralDeltaIP.Exterior
