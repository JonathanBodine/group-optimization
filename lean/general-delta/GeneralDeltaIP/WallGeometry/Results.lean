import GeneralDeltaChallenges.WallGeometry
import GeneralDeltaIP.PathRealize.Results
import GeneralDeltaIP.WallSelection.Results
import GeneralDeltaIP.BoxProjection.Results

/-! # Projecting exactly to the binary potential space of a subdivided wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Subdivision Grid Replication Interior

variable {E I V : Type} {U : Space E} {n m r p k D : ℕ} {e : Edge (2*r)}

theorem fromPatterns [Fintype E] (h : BoxGrid.Patterns U (2*r)) : WallOn U r :=
  realize U (lo r) (hi r) (h _ (selection r))

theorem wallMinor : WallMinor := by
  intro k p r _
  obtain ⟨n,draw⟩ := BoxGrid.eitherPatterns k p (2*r)
  exact ⟨n,fun U len no grid ↦ (draw U len no grid).imp fromPatterns fromPatterns⟩

theorem wallCap : WallCap := by
  intro D p r _
  obtain ⟨n,draw⟩ := BoxGrid.capPatterns D p (2*r)
  exact ⟨n,fun L cap no grid ↦ (draw L cap no grid).imp fromPatterns fromPatterns⟩

end GroupOptimization.GeneralDeltaIP.Wall
