import GeneralDeltaChallenges.CliqueParents
import GeneralDeltaChallenges.Assembly

/-! # Parent recovery and excluded cliques as the remaining structural inputs -/

namespace GroupOptimization.GeneralDeltaIP

def Clique.Structural : Prop := Clique.Recover → Clique.Excluded → BoundedDistance

def ParentRoute : Prop := Clique.Recover → Clique.Excluded → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP
