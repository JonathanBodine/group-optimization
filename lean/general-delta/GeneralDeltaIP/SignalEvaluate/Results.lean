import GeneralDeltaChallenges.SignalSchedule

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Border Timed
open scoped Classical

theorem collectEval : Collect := by
  intro I R C _ _ p w f
  funext c
  simp only [evaluate, collect, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single_of_mem (p i) (mem_univ _)]
  · simp
  · intro r _ ne
    simp [ne.symm]

theorem splitSum : SplitSum := by
  intro I J R _ _ p q w
  funext r
  unfold collect
  rw [Fintype.sum_sum_type]
  rfl

theorem readTest : ReadTest := by
  intro R C S T I J _ _ _ P M w j
  rw [collectEval, collectEval]
  unfold evaluate
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : M.test j ≤ M.time i <;> simp [table, reading, atTest, h, mul_add]

theorem closed : Closed := by
  intro R C S T I J _ _ _ P o M x z w
  have cancel (a b : Relations.Bits R) : a + b + a = b := by
    funext i
    exact (show ∀ u v : ZMod 2, u + v + u = v by decide) (a i) (b i)
  have test : ∀ a b c : ZMod 2, a + b + c = 0 ↔ a + c = b := by decide
  simp only [runs, value, add_right_inj, cancel, test]
  apply and_congr_right
  intro eq
  apply forall_congr'
  intro j
  rw [eq, readTest P M w j]

end GroupOptimization.GeneralDeltaIP.Signal
