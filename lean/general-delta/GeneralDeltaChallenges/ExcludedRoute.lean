import GeneralDeltaChallenges.CliqueMain

/-! # The distance result with the large-clique case discharged -/

namespace GroupOptimization.GeneralDeltaIP

def Clique.LastCase : Prop := Clique.Excluded → BoundedDistance

def ExcludedRoute : Prop := Clique.Excluded → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP
