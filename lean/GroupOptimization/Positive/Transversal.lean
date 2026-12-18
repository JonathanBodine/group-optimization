module

public import GroupOptimization.Positive.Loss
public import GroupOptimization.Positive.Regions
import GroupOptimization.CongruencySubmodular.PositiveTransversal

/-!
# The positive-set bound for families given by binary closure
-/

@[expose] public section

namespace GroupOptimization.Positive

/-- Paper I, Theorem 1.2. For every finite abelian group G of order m, at most
12(m−1) vertices suffice to meet all strictly positive members of a ring family
containing the empty set, for any normalized supermodular real reward that is
nonpositive on all members of label zero. -/
theorem transversalBound (V G : Type*) [DecidableEq V] [Fintype V] [AddCommGroup G]
    [Fintype G] : RewardBound V G (12 * (Fintype.card G - 1)) :=
  (CongruencySubmodular.positiveTransversal V G).reward

end GroupOptimization.Positive
