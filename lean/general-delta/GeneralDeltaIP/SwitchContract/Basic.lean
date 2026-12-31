import GeneralDeltaChallenges.SwitchContract

/-! # Summing readings over a partition of the vertices -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Matrix Relations Finset
open scoped Classical

theorem collectRows : Collect := by
  intro I V W _ _ A q
  constructor
  · intro u
    funext i
    change collect A q i ⬝ᵥ u = A i ⬝ᵥ (u ∘ q)
    rw [dotProduct,dotProduct]
    simp only [collect,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_eq_single_of_mem (q v) (mem_univ _)]
    · simp
    intro w _ ne
    simp [ne.symm]
  intro even i
  unfold collect
  rw [sum_comm]
  refine Eq.trans ?_ (even i)
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single_of_mem (q v) (mem_univ _)]
  · simp
  intro w _ ne
  simp [ne.symm]

end GroupOptimization.GeneralDeltaIP.Switch
