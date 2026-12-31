import GeneralDeltaChallenges.ValueSearch

/-! # Bisection of an integer interval

With fuel f an interval of width at most 2^f can be reduced to adjacent
endpoints of opposite answers. This requires only endpoint conditions.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

variable (test : ℤ → Bool)

theorem valueSteps_length (fuel : ℕ) (lo hi : ℤ) :
    (valueSteps test fuel lo hi).2.length ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [valueSteps]
  | succ n ih =>
    rw [valueSteps]
    split
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)
    · simp

theorem valueSteps_mem (fuel : ℕ) (lo hi V : ℤ)
    (hv : V ∈ (valueSteps test fuel lo hi).2) : lo < V ∧ V < hi := by
  induction fuel generalizing lo hi with
  | zero => simp [valueSteps] at hv
  | succ n ih =>
    rw [valueSteps] at hv
    split at hv
    · simp only [List.mem_cons] at hv
      rcases hv with he | hv
      · omega
      split at hv <;> have := ih _ _ hv <;> omega
    · simp at hv

theorem valueSteps_endpoints (fuel : ℕ) (lo hi : ℤ)
    (hlt : lo < hi) (hw : hi - lo ≤ (2 : ℤ) ^ fuel)
    (hl : test lo = true) (hh : test hi ≠ true) :
    let v := (valueSteps test fuel lo hi).1
    test v = true ∧ test (v + 1) ≠ true := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    exact ⟨hl, by simpa only [valueSteps, show lo + 1 = hi by omega] using hh⟩
  | succ n ih =>
    rw [pow_succ] at hw
    rw [valueSteps]
    split
    · dsimp only
      split
      · next hm => exact ih _ _ (by omega) (by omega) hm hh
      · next hm => exact ih _ _ (by omega) (by omega) hl hm
    · exact ⟨hl, by simpa only [show lo + 1 = hi by omega] using hh⟩

end GroupOptimization.GeneralDeltaIP.Gain
