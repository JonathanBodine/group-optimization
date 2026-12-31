import GeneralDeltaChallenges.ReadingProgram
import GeneralDeltaIP.ReadingCap.Results

/-! # Two presentations of the equations on the readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem readSpace : ReadSpace := by
  intro N B h
  have eq : overQ B.R * overQ B.A = 1 := by
    unfold overQ
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have map : overQ B.proj = 1 - overQ B.A * overQ B.R := by
    unfold Chart.proj overQ
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact map_sub _
  have goal : rowSpace B.Aᵀ = Binary.dual (rowSpace B.proj) := by
    rw [rowSpace_eq_range, transpose_map, transpose_transpose, dual_rowSpace]
    ext z
    change (∃ x, overQ B.A *ᵥ x = z) ↔ overQ B.proj *ᵥ z = 0
    rw [map,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero]
    constructor
    · rintro ⟨x,rfl⟩
      rw [mulVec_mulVec x,eq,one_mulVec]
    exact fun e ↦ ⟨_,e.symm⟩
  rw [space,goal,Binary.dual_dual]

end GroupOptimization.GeneralDeltaIP.Gain.Reading
