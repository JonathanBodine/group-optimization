import TrimodularIP.RecoveryCode.Weights

/-! # A computable bisection budget with the original affine offset -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

def mass (c : Vec ℤ n) := ∑ i, |c i|

def lower (h : X.Admissible) (c : Vec ℤ n) := -mass c - c ⬝ᵥ offset h

def upper (h : X.Admissible) (c : Vec ℤ n) := mass c + 1 - c ⬝ᵥ offset h

def count (n f : ℕ) := n + (n+2)^f + 2

theorem objective_interval (h : X.Admissible) (c : Vec ℤ n) (hx : X.Feasible (realVec x)) :
    lower h c ≤ reward h c ⬝ᵥ x ∧ reward h c ⬝ᵥ x < upper h c := by
  have he : |c ⬝ᵥ slacks h x| ≤ mass c := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rcases slack_bit h hx j with e|e <;> simp [e]
  rw [slacks,dotProduct_add,dotProduct_mulVec,abs_le] at he
  unfold lower upper reward
  omega

theorem interval_length (h : X.Admissible)
    (hc : ∀ i, (c i).natAbs ≤ 2 ^ ((n+2)^f)) :
    lower h c < upper h c ∧ upper h c - lower h c ≤ 2 ^ count n f := by
  have hm : 0 ≤ mass c := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold lower upper
  refine ⟨by omega,?_⟩
  have hs : mass c ≤ (n:ℤ) * 2 ^ ((n+2)^f) := by
    have e (i : Fin n) (_ : i ∈ univ) : |c i| ≤ (2:ℤ) ^ ((n+2)^f) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hc i
    simpa [mass] using sum_le_sum e
  have hn : (n:ℤ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have ht := hs.trans_lt (mul_lt_mul_of_pos_right hn (show (0:ℤ) < 2 ^ ((n+2)^f) by positivity))
  rw [count,pow_add,pow_add]
  omega

structure Window (X : UnitBox (Fin m) n) (w : Vec ℤ n) (a b : ℤ) (k : ℕ) : Prop where
  lt : a < b
  length : b-a ≤ 2^k
  covers : ∀ x : Vec ℤ n, X.Feasible (realVec x) → a ≤ w ⬝ᵥ x ∧ w ⬝ᵥ x < b

theorem window (h : X.Admissible) (hc : ∀ i, (c i).natAbs ≤ 2 ^ ((n+2)^f)) :
    Window X (reward h c) (lower h c) (upper h c) (count n f) :=
  ⟨(interval_length h hc).1,(interval_length h hc).2, fun _ ↦ objective_interval h c⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
