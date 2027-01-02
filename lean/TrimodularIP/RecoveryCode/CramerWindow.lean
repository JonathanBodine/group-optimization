import TrimodularIP.RecoveryCode.Window

/-! # Bisection budget for the Cramer objective bound in Theorem 3.6 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin RationalTape
open scoped Classical

def cramerCount (n W : ℕ) : ℕ := n*n + (W+1)*n + n + W + 2

theorem cramerWindow {m n W : ℕ} {X : UnitBox (Fin m) n} {w : Vec ℤ n}
    (hx : X.Admissible) (hw : (X.encoded w).width ≤ W) :
    Window X w (-(X.objectiveBound w : ℤ)) ((X.objectiveBound w : ℤ) + 1) (cramerCount n W) := by
  refine ⟨by omega, ?_, fun x he ↦ ?covers⟩
  case covers =>
    have ha := abs_le.mp (objective_bound_int hx.full he w)
    omega
  have mag (z : ℤ) (h : ratSize (z : ℚ) ≤ W) : z.natAbs ≤ 2 ^ W := by
    simp only [ratSize, Rat.num_intCast] at h
    exact (Nat.size_le.mp (show z.natAbs.size ≤ W by omega)).le
  have hq : (Value.integerMatrix X.Q).width ≤ (X.encoded w).width := le_max_left ..
  have ha : (Value.integerVector X.a).width ≤ (X.encoded w).width :=
    (le_max_left ..).trans (le_max_right ..)
  have hc : (Value.integerVector w).width ≤ (X.encoded w).width :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hQ : (univ.sup fun i ↦ univ.sup fun j ↦ (X.Q i j).natAbs) ≤ 2 ^ W := by
    refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ mag _ ?_
    exact (Value.rats_entry (intVec ℚ (X.Q i)) j).trans
      ((Finset.le_sup (f := fun i ↦ (Value.integerVector (X.Q i)).width) (mem_univ i)).trans
        (hq.trans hw))
  have hA : (univ.sup fun i ↦ (X.a i).natAbs) ≤ 2 ^ W :=
    Finset.sup_le fun i _ ↦ mag _ ((Value.rats_entry (intVec ℚ X.a) i).trans (ha.trans hw))
  have hE : X.entrySize ≤ 2 ^ (W+1) := by
    have ht : 0 < (2:ℕ)^W := by positivity
    rw [entrySize, pow_succ]
    omega
  have hs : ∑ i, (w i).natAbs ≤ n * 2^W := by
    have h (i : Fin n) (_ : i ∈ univ) : (w i).natAbs ≤ 2^W :=
      mag _ ((Value.rats_entry (intVec ℚ w) i).trans (hc.trans hw))
    simpa using sum_le_sum h
  have hn := (Nat.lt_two_pow_self (n := n)).le
  have hb : X.objectiveBound w ≤ 2 ^ (n*n + (W+1)*n + n + W) := by
    rw [objectiveBound, pow_add, pow_add, pow_add, pow_mul, pow_mul, mul_assoc _ (2^n) (2^W)]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n))
        (Nat.pow_le_pow_left hE n)) (hs.trans (Nat.mul_le_mul_right _ hn))
  have hb' : (X.objectiveBound w : ℤ) ≤ (2:ℤ) ^ (n*n + (W+1)*n + n + W) := by
    exact_mod_cast hb
  have ht : 0 < (2:ℤ) ^ (n*n + (W+1)*n + n + W) := by positivity
  rw [cramerCount, pow_add]
  omega

end GroupOptimization.TrimodularIP.UnitBox.Recovery
