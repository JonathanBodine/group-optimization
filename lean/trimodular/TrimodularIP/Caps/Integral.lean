import TrimodularIP.Caps.Complete
import TrimodularIP.Obstruction.Linked
import TrimodularIP.Sites.Divergence

/-! # From complete linkage and caps to integral decompositions -/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Caps

open Sites Sites.Projection

/-- Theorems 6.12 and 7.1 as a single bound, uniform in all data. -/
theorem uniformGlobal : UniformGlobal := by
  refine ⟨max Obstruction.linkageBound capThreshold,fun h G ↦ ?_⟩
  exact le_max_iff.mpr (or_iff_not_imp_left.mpr fun hh ↦
    completeBound G (Obstruction.linked G (lt_of_not_ge hh)))

/-- Theorem 5.1, including the uniform bound for every decomposition. -/
theorem integral : IntegralDecompositions := integral_of_global uniformGlobal

end GroupOptimization.TrimodularIP.Caps
