import GeneralDeltaChallenges.LinkedDisk
import GeneralDeltaIP.Binary.Metric
import GeneralDeltaIP.RepairBasics.Results

/-! # Clearing the output of a short boundary -/

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Relations PairRepair Binary Module

theorem short : Short := by
  intro E M _ _ T
  let R := dual T ⊓ LinearMap.ker (marks E M)
  have zero (x) (hx : x ∈ R) : marks E M x = 0 := LinearMap.mem_ker.mp hx.2
  refine ⟨R,?_,?_,?_⟩
  · intro x hx
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (zero x hx) i
  · intro D
    rintro _ ⟨x,hx,rfl⟩
    rw [zero x (cut_le _ _ hx)]
    exact Submodule.zero_mem _
  · rw [distance_comm,distance_of_le (show R ≤ dual T from inf_le_left)]
    have rk := finrank_map_add_finrank_inf_ker (dual T) (marks E M)
    have bound := ((dual T).map (marks E M)).finrank_le
    rw [finrank_pi] at bound
    unfold R
    omega

end GroupOptimization.GeneralDeltaIP.LinkedTest
