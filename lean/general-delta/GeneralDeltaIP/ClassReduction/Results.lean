import GeneralDeltaIP.ClassReduction.Binary
import GeneralDeltaIP.ClassReduction.Signed

/-! # From class rounding to conformal splitting -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem classReduction : ClassReduction := by
  intro P a d closed round
  obtain ⟨B, pos, words⟩ := round.words
  exact words.splitting closed pos

end GroupOptimization.GeneralDeltaIP.Gain
