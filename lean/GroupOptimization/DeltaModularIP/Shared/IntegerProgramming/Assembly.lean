import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Clique
import GroupOptimization.DeltaModularIP.Shared.Pricing.Uniform
import GroupOptimization.DeltaModularIP.Shared.RankError.Distance

/-! # Replaceable inputs to the general theorem

The proof only needs pricing for a group bound equal to the cap, and only
at caps above three. A structural proof can give a uniform comparison,
a bound in binary charts, or the three inputs of the clique argument.
-/

namespace GroupOptimization.DeltaModularIP.Shared

/-- The common pricing input, independently of how a distance bound is obtained. -/
def Pricing.Remaining : Prop := ∀ D : ℕ, 4 ≤ D → ∀ a : ℕ, Pricing.NarrowAt D D a

end GroupOptimization.DeltaModularIP.Shared
