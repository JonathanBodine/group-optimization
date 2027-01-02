import TrimodularIP.Rounding.ProjectedSites
import TrimodularIP.Rounding.TriangleSites

/-! # Appendix A.4. Projection, pair minima and the final TU split -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset Function Representatives Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v x : ι → ℤ}

theorem all_pairs_by_projection (hv : UnitSpace V) (he : Excludes V m)
    (ht : Triangle V m 0 v) (hb : ∀ i, v i ≤ 1)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) :
    AllPairs V m := by
  obtain ⟨a,ha⟩ := shade_exists hv he 0
  exact triangleSites hv he ha ht hb (siteLift hv ha hadj ht.1) hadj

end GroupOptimization.TrimodularIP.Neighbors
