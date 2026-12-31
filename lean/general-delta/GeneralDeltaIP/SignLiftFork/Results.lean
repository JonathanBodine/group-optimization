import GeneralDeltaChallenges.SignLiftExtract
import GeneralDeltaIP.WallGeometry.Results

/-! # A wall projection or a cone minor in the dual -/

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Binary Saturation Grid BoxGrid Interior Triangular Wall
open scoped Classical

theorem fork : Fork := by
  intro p r k
  obtain ⟨d,draw⟩ := chordPatterns p (2*r) k
  obtain ⟨n,retain⟩ := Mosaic.plain 0 (max (2*r+4) (d+5))
  refine ⟨n,?_⟩
  intro E _ L cap ban minor
  have count : tau (modTwo L) ≤ 0 := by
    simpa only [Nat.log_one_right] using
      (tau_modTwo_le_log_rho L).trans (Nat.log_mono_right cap)
  obtain ⟨S,grid,graph|co⟩ := retain _ count minor
  · have pattern : Patterns (project (modTwo L) S) (2*r) :=
      graphicPatterns _ (2*r) graph (grid.trans (gradient_minor (le_max_left _ _)))
    exact .inl (fromPatterns (Patterns.inside pattern))
  have chord := opposite _ d co (grid.trans (gradient_minor (le_max_right _ _)))
  exact (draw _ (chordsInside _ S d chord) ban).imp_left fromPatterns

end GroupOptimization.GeneralDeltaIP.SignLift
