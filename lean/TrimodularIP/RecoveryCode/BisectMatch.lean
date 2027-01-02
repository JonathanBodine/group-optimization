import TrimodularIP.RecoveryCode.Halve
import TrimodularIP.Algorithm.BisectPlan
import TrimodularIP.Algorithm.PlanCount

/-! # The forward loop and the recursive bisection of Theorem 3.6 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

theorem interval_first (q : ℤ → Bool) (a b : ℤ) (k : ℕ) :
    interval q a b (k+1) = interval q (advance q a b).1 (advance q a b).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [interval, ih]; rfl

theorem interval_bisect (q : ℤ → Bool) (a b : ℤ) (k : ℕ) :
    (interval q a b k).1 = bisect q k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [interval_first, ih, bisect]
    by_cases h : b ≤ a+1
    · cases k <;> simp [advance, bisect, h]
    cases hm : q ((a+b)/2) <;> simp [advance, h, mid, hm]

/-- Sufficient budgets give identical trees of active queries, including
on branches with inconsistent replies. -/
theorem bisectPlan_fuel {a b : ℤ} {k j : ℕ}
    (hk : b-a ≤ 2^k) (hj : b-a ≤ 2^j) :
    bisectPlan k a b = bisectPlan j a b := by
  induction k generalizing a b j with
  | zero =>
    rw [pow_zero] at hk
    rw [bisectPlan_done j a b (by omega), bisectPlan]
  | succ k ih =>
    cases j with
    | zero =>
      rw [pow_zero] at hj
      rw [bisectPlan_done (k+1) a b (by omega), bisectPlan]
    | succ j =>
      rw [pow_succ] at hk hj
      simp only [bisectPlan]
      split
      · rfl
      rw [ih (a := (a+b)/2) (b := b) (j := j) (by omega) (by omega),
          ih (a := a) (b := (a+b)/2) (j := j) (by omega) (by omega)]

/-- Count one test for every iteration before the forward interval freezes. -/
theorem interval_count (q : ℤ → Bool) (a b : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.range k, if (interval q a b i).2 ≤ (interval q a b i).1+1
      then 0 else 1) = (bisectPlan k a b).count q := by
  induction k generalizing a b with
  | zero => simp [bisectPlan, QueryPlan.count]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [interval_first, ih]
    simp only [interval, bisectPlan]
    by_cases h : b ≤ a+1
    · simp [advance, h, bisectPlan_done k a b h, QueryPlan.count]
    cases hm : q ((a+b)/2) <;> simp [advance, h, mid, hm, QueryPlan.count]

variable {ι : Type} [Fintype ι] {n : ℕ} (X : UnitBox ι n) (w : Fin n → ℤ)

theorem bisectPlan_trialValuePlan {k : ℕ} (hk : 2 * X.objectiveBound w + 1 ≤ 2^k) :
    bisectPlan k (-(X.objectiveBound w : ℤ)) ((X.objectiveBound w : ℤ)+1) =
      X.trialValuePlan w := by
  let B := X.objectiveBound w
  have he : (B:ℤ)+1 - (-(B:ℤ)) = ((2*B+1:ℕ):ℤ) := by omega
  have hs : 2*B+1 < 2^(2*B+1).size := Nat.size_le.mp le_rfl
  unfold trialValuePlan
  apply bisectPlan_fuel
  · rw [he]
    exact_mod_cast hk
  · rw [he]
    exact_mod_cast hs.le

theorem interval_trialValue (q : ℤ → Bool) {k : ℕ} (hk : 2 * X.objectiveBound w + 1 ≤ 2^k) :
    (interval q (-(X.objectiveBound w : ℤ)) ((X.objectiveBound w : ℤ)+1) k).1 =
      X.trialValue w q := by
  rw [interval_bisect, ← bisectPlan_run, bisectPlan_trialValuePlan X w hk, trialValuePlan_run]

end GroupOptimization.TrimodularIP.UnitBox.Recovery
