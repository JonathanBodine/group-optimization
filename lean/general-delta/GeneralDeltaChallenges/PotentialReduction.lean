import GeneralDeltaChallenges.BaseFactors
import GeneralDeltaChallenges.FarmRound
import GeneralDeltaChallenges.PanelSites

/-! # From bounded farm pricing to potential pricing on a signed factor -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

def PotentialReduction : Prop := FarmPricing → Terminals.PotentialPricing

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
