import GeneralDeltaChallenges.One
import GeneralDeltaIP.Restore.Basic

/-! # Distance under an independent regular summand or a single equality -/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : Submodule (ZMod 2) (ι → ZMod 2)} (U : Submodule (ZMod 2) (κ → ZMod 2))

theorem Regular.independent_le (hp : Regular P) :
    regularDistance (Binary.directSum P U) ≤ regularDistance U := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  refine ((hp.directSum hr).bound _).trans_eq ?_
  rw [← he, distance_eq_max_deficit, deficit_directSum, deficit_directSum,
    ← distance_eq_max_deficit]

theorem Regular.edge_le (hp : Regular P) (i : ι) (j : κ) :
    regularDistance (matching P U (fun _ : Unit ↦ i) (fun _ ↦ j)) ≤ regularDistance U := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  refine ((hp.matching_edge hr i j).bound _).trans ?_
  rw [← he, distance_eq_max_deficit, distance_eq_max_deficit]
  exact max_le_max (deficit_matching_le _ _ _ _ _) (deficit_matching_le _ _ _ _ _)

end GroupOptimization.GeneralDeltaIP.Binary
