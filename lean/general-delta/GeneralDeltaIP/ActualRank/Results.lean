import GeneralDeltaChallenges.ActualGround
import GeneralDeltaIP.CoreOriented.Results
import GeneralDeltaIP.SignedReduction.Results
import GeneralDeltaIP.Saturation.RankLoss
import GeneralDeltaIP.Trace.Basic
import GeneralDeltaIP.Replication.Read

/-! # Rank loss for actual signed readings and their retained columns -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Binary Module Saturation Gain.Reading

theorem compareRanks : CompareRanks := by
  intro N m D k t L A cap nearQ nearB E
  have loss := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) E
  have rational := finrank_le_finrank_add_distance (project (readings ℚ A) E) (project L E)
  have binary := finrank_le_finrank_add_distance
    (project (modTwo L) E) (project (readings (ZMod 2) A) E)
  rw [distance_comm] at nearQ
  have q := (distance_project_le _ _ E).trans nearQ
  have b := (distance_project_le _ _ E).trans nearB
  omega

theorem preserve : Preserve := by
  intro N m p k A S s simple retained defect
  obtain ⟨inj,_,root,total,localRank⟩ := retained
  have sub : readings ℚ (A.submatrix id s) ≤ readings ℚ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨s i,rfl⟩
  constructor
  · intro E
    have q := (Submodule.finrank_mono (project_mono sub E)).trans (defect E)
    have b := localRank E
    omega
  have dim : finrank ℚ (readings ℚ (A.submatrix id s)) = p := by
    rw [readings,← Matrix.rank_eq_finrank_span_cols]
    exact readingRank (inverse _ (Core.simple_select simple inj) root).1 ℚ
  have bound := defect (Set.range (id : Fin N → Fin N))
  rw [Trace.finrank_project_range,Trace.finrank_project_range,
    Replication.copies_id,Replication.copies_id] at bound
  rw [distance_comm,distance_of_le sub,dim]
  omega

end GroupOptimization.GeneralDeltaIP.Actual
