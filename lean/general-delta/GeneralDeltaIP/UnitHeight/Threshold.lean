import GeneralDeltaChallenges.UnitPotentials

/-! # Signed height thresholds

The odd threshold at index t takes the sign of an integer outside
the interval from −t to t and vanishes inside. A unit rise crosses
exactly one threshold, whether its endpoints are positive or negative.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.UnitHeight

open Matrix Finset

def level (t : ℕ) (z : ℤ) : ℤ := if t < z then 1 else if z < -(t : ℤ) then -1 else 0

theorem level_neg (t : ℕ) (z : ℤ) : level t (-z) = -level t z := by
  unfold level
  split_ifs <;> omega

theorem level_ne {t : ℕ} {z : ℤ} (h : (t : ℤ) < |z|) : level t z ≠ 0 := by
  rw [abs_eq_max_neg] at h
  unfold level
  split_ifs <;> omega

private theorem cross {a b : ℤ} (step : b - a = 0 ∨ b - a = 1) (t : ℕ) :
    level t b - level t a =
      if b - a = 1 ∧ max a (-b) = (t : ℤ) then 1 else 0 := by
  unfold level
  split_ifs <;> omega

variable {V : Type} {N c : ℕ} (D : Wiring V N) (z : V → ℤ)

def word (t : ℕ) (i : Fin N) : ℤ := level t (z (D.dst i)) - level t (z (D.src i))

theorem words (step : ∀ i, z (D.dst i) - z (D.src i) = 0 ∨ z (D.dst i) - z (D.src i) = 1) :
    (∀ t i, word D z t i = 0 ∨ word D z t i = 1) ∧
      (∀ i, ∑ t : Fin c, word D z t.val i ≤ 1) := by
  have eq (i t) := cross (step i) t
  constructor
  · intro t i
    rw [word, eq]
    split <;> simp
  intro i
  by_cases hit : ∃ t : Fin c, word D z t.val i ≠ 0
  · obtain ⟨t, ht⟩ := hit
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · rw [word, eq]; split <;> simp
    intro s _ ne
    rw [word, eq] at ht ⊢
    have diff := Fin.val_ne_of_ne ne
    split_ifs at ht ⊢ <;> omega
  rw [sum_eq_zero fun t _ ↦ by_contra fun e ↦ hit ⟨t, e⟩]
  exact zero_le_one

end GroupOptimization.GeneralDeltaIP.Gain.UnitHeight
