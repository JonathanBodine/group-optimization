import GeneralDeltaIP.ValueSearch.Results
import TrimodularIP.RecoveryCode.BisectMatch

/-! # Agreement of the counted loop with the value search

The program uses a polynomial count determined by the dimension. Once the
endpoints are adjacent it leaves the interval unchanged. Thus extra iterations
preserve the answer even when the test is not monotone.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.ValueCode

open TrimodularIP.UnitBox.Recovery

variable (q : ℤ → Bool)

private theorem done {a b : ℤ} (h : b ≤ a + 1) (n : ℕ) :
    interval q a b n = (a,b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [interval, ih, advance, ite_eq_left h]

private theorem agreement {a b : ℤ} {f n : ℕ} (hw : b - a ≤ 2^f) (hn : f ≤ n) :
    (interval q a b n).1 = (valueSteps q f a b).1 := by
  induction f generalizing n a b with
  | zero =>
    rw [pow_zero] at hw
    rw [done q (by omega)]
    rfl
  | succ f ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases h : b ≤ a + 1
      · rw [done q h, valueSteps, ite_eq_right (not_lt.mpr h)]
      rw [pow_succ] at hw
      rw [interval_first, advance, ite_eq_right h, valueSteps, ite_eq_left (not_le.mp h)]
      unfold mid
      dsimp only
      split <;> exact ih (by omega) (by omega)

theorem value_eq {N : ℕ} {c : Fin N → ℤ} {n : ℕ} (h : (2 * (norm c).natAbs).size ≤ n)
    (hu : q (norm c + 1) ≠ true) :
    bestValue q c = some (interval q (-norm c) (norm c + 1) n).1 := by
  have hs : 2 * (norm c).natAbs < 2 ^ (2 * (norm c).natAbs).size := Nat.size_le.mp le_rfl
  have hi : (2 : ℤ) * (norm c).natAbs < 2 ^ (2 * (norm c).natAbs).size := by exact_mod_cast hs
  rw [agreement q (by omega) h]
  simp only [bestValue, bestRun, ite_eq_right hu]

end GroupOptimization.GeneralDeltaIP.Gain.ValueCode
