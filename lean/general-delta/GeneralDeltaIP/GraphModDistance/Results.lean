import GeneralDeltaChallenges.GraphParity
import GeneralDeltaIP.CoreNear.Erase
import GeneralDeltaIP.ColumnLoss.Results
import GeneralDeltaIP.Saturation.Basis

/-! # Distance between the binary column space and the saturated reduction -/

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Matrix Binary Saturation Gain.Reading Actual

private theorem residue_readings {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    readings (ZMod 2) (residue A) = readings (ZMod 2) A := by
  have eq : (residue A).map (Int.castRingHom (ZMod 2)) = A.map (Int.castRingHom (ZMod 2)) := by
    ext e j
    change ((A e j % 2 : ℤ) : ZMod 2) = (A e j : ZMod 2)
    have two : (2 : ZMod 2) = 0 := by decide
    simp [Int.emod_def,two]
  rw [readings,eq,readings]

theorem modDistance : ModDistance := by
  intro D I hi
  have sub : readings (ZMod 2) I.A ≤ modTwo (readings ℚ I.A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem_modTwo.mpr ⟨I.A.col j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  rw [residue_readings,distance_comm,distance_of_le sub,finrank_modTwo]
  change Module.finrank ℚ (Core.columns ℚ I.A) -
    Module.finrank (ZMod 2) (Core.columns (ZMod 2) I.A) ≤ _
  rw [Core.columns_rank,Core.columns_rank,Nat.sub_le_iff_le_add']
  exact (rank_le_card_width _).trans ((Fintype.card_fin _).le.trans (columnLoss I hi))

end GroupOptimization.GeneralDeltaIP.GraphGuide
