import GeneralDeltaChallenges.ExteriorDisk
import GeneralDeltaIP.ExteriorCost.Results
import GeneralDeltaIP.ExteriorRepeat.Results
import GeneralDeltaIP.CyclicSample.Results

/-! # Bounded tests for a cyclic table using distinct observations -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open CyclicTest
open scoped Classical

theorem diskSample : DiskSample := by
  intro e
  obtain ⟨k, cheap⟩ := rimCost e
  obtain ⟨b, w, witness⟩ := smallTest k
  refine ⟨b, w, ?_⟩
  intro J _ n f test
  by_contra fail
  obtain ⟨C, few, bad⟩ := witness f fail
  have maxSize : C.ncard ≤ n+1 := by
    simpa only [Nat.card_fin] using Set.ncard_le_card C
  obtain ⟨u, keep⟩ := pad (m := min w n) C (by omega) (min_le_right _ _)
  obtain ⟨R, size, reps⟩ := distinctRows (select f u)
  have count : Fintype.card R ≤ 2^(w+1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [Fintype.card_fin] at size
    exact size.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply bad u keep
  apply repeatGood (select f u) (fun j : R ↦ j.val) k reps
  exact cheap _ (test _ reps.1 count u (min_le_left _ _))

end GroupOptimization.GeneralDeltaIP.Exterior
