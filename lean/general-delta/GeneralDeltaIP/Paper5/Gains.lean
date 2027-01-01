import GeneralDeltaChallenges.Paper5Walls
import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains

/-! # Theorem 5.3 from the full spectrum theorem of Paper II -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

theorem directedGains : DirectedGains := by
  intro m hm
  obtain ⟨κ, _, _, result⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨max 1 (κ m), le_max_left .., ?_⟩
  intro G _ _ lo hi V E _ _ D gap
  obtain ⟨X,H,hX,hH,eq⟩ := result m hm G lo hi V E D gap
  exact ⟨X,H,hX.trans (le_max_right ..),hH,eq⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
