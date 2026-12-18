import OAI.Optimization.LinearProgramming.PriceGame.StatesMass
import OAI.Optimization.LinearProgramming.PriceGame.MomentLocalCost
import OAI.Optimization.LinearProgramming.PriceGame.MomentScoreBound

/-! Concrete bounds for the trial tree and arithmetic in Sections 5 and 7. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Complexity

open States.Mass (depth)

def probes : ℕ := 2 ^ 600 + 1

/-- Count every call, including the root and all leaf calls. -/
def nodeCount (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => 1 + b * nodeCount b l

theorem nodeCount_le (b l : ℕ) : nodeCount b l ≤ (b + 1) ^ l := by
  induction l with
  | zero => simp [nodeCount]
  | succ l ih =>
    have hpow : 1 ≤ (b + 1) ^ l := Nat.one_le_pow l (b + 1) (by omega)
    calc
      nodeCount b (l+1) = 1 + b * nodeCount b l := rfl
      _ ≤ (b + 1) ^ l + b * (b + 1) ^ l := Nat.add_le_add hpow (Nat.mul_le_mul_left _ ih)
      _ = (b+1) ^ (l+1) := by rw [pow_succ]; ring

theorem const_pow_depth_le (n b k : ℕ) (hn : 0 < n) (hb : b ≤ 2 ^ k) :
    b ^ depth n ≤ (2 * n) ^ k := by
  have hd : 2 ^ depth n ≤ 2 * n := by
    rw [depth, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne')
  calc
    b ^ depth n ≤ (2 ^ k) ^ depth n := Nat.pow_le_pow_left hb _
    _ = (2 ^ depth n) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ (2 * n) ^ k := Nat.pow_le_pow_left hd _

private theorem branching_pow_le (k : ℕ) (hk : 1 ≤ k) :
    2*(2^k+1)+1 ≤ (2:ℕ)^(k+2) := by
  have h : 2 ≤ (2:ℕ)^k := by
    calc
      2 = (2:ℕ)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  rw [show k+2 = (k+1)+1 from rfl, pow_succ 2 (k+1), pow_succ 2 k]
  omega

theorem trial_nodes_le (n : ℕ) (hn : 0 < n) :
    nodeCount (2 * probes) (depth n) ≤ (2 * n) ^ 602 := by
  unfold probes
  have hb := branching_pow_le 600 (by omega)
  have he : (2:ℕ)^(600+2) = 2^602 :=
    congrArg (fun k : ℕ => 2^k) (show (600:ℕ)+2 = 602 by rfl)
  exact (nodeCount_le _ _).trans
    (const_pow_depth_le n _ 602 hn (hb.trans_eq he))

/-- Bound for the largest baseline on the first `d` levels. -/
def priceMax (R G : ℕ) : ℕ → ℕ
  | 0 => R + 1
  | d+1 => 2 * G * (2*(R+1) + priceMax R G d)

theorem priceMax_le (R G d : ℕ) :
    priceMax R G d ≤ (R+1) * (8*G+1)^d := by
  induction d with
  | zero => simp [priceMax]
  | succ d ih =>
    have hp : 1 ≤ (8*G+1)^d := Nat.one_le_pow d _ (by omega)
    have hR : R+1 ≤ (R+1) * (8*G+1)^d := by simpa using Nat.mul_le_mul_left (R+1) hp
    calc
      priceMax R G (d+1) ≤ 2*G*(2*((R+1)*(8*G+1)^d) + (R+1)*(8*G+1)^d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hR) ih)
      _ ≤ (R+1) * (8*G+1)^(d+1) := by rw [pow_succ]; nlinarith only [Nat.zero_le ((R+1)*(8*G+1)^d), Nat.zero_le (G*((R+1)*(8*G+1)^d))]

/-- Binary logarithm bound, including the common denominator `Q` for prices. -/
theorem price_numerator_lt (Q R G d : ℕ) :
    Q * priceMax R G d <
      2 ^ (Q.log2+1 + ((R+1).log2+1) + d*((8*G+1).log2+1)) := by
  have hQ := Nat.lt_log2_self (n := Q)
  have hR := Nat.lt_log2_self (n := R+1)
  have hG := Nat.lt_log2_self (n := 8*G+1)
  calc
    Q * priceMax R G d ≤ (Q*(R+1)) * (8*G+1)^d := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (priceMax_le ..)
    _ < (2^(Q.log2+1)*2^((R+1).log2+1)) * (2^((8*G+1).log2+1))^d := by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hQ (by omega)) (by positivity))
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ hR.le
      · exact Nat.pow_le_pow_left hG.le _
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm d]

end Complexity
end PriceGame
end LinearProgramming
end Optimization
end OAI
