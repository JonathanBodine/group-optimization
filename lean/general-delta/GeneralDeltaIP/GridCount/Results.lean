import GeneralDeltaIP.GridCount.Estimate

/-! # Linear density in both polarities of the binary grid class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem density : Density := by
  intro n hn
  obtain ⟨c,bound⟩ := growthBound n hn 1 le_rfl
  refine ⟨2^1 + flatCost 2 * c, by omega,?_⟩
  intro E _ U excluded F
  have h := Averaging.flat_density (n := n) (c := c) bound excluded (flat_hull U F)
  rw [rank_hull] at h
  exact (pts_mono U (sub_hull U F)).trans h

end GroupOptimization.GeneralDeltaIP.Grid
