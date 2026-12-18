import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Euclidean reduction with charged quotient/remainder calls

The input integers in this procedure have been constructed by the algorithm.
Each division appears in the trace and its implementation cost is charged
separately. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

/-- A deterministic callback returning the two outputs of division. Only
calls with positive divisor need satisfy the specification. -/
structure EuclidDivider where
  run : ℕ → ℕ → ℕ × ℕ
  spec (a b : ℕ) (hb : 0 < b) :
    a = (run a b).2 + b * (run a b).1 ∧ (run a b).2 < b

/-- The mathematical reference implementation of the callback. Its invocation
cost is supplied by the caller, just as for any other divider. -/
def natEuclidDivider : EuclidDivider where
  run a b := (a / b, a % b)
  spec a b hb := ⟨(Nat.mod_add_div a b).symm, Nat.mod_lt a hb⟩

/-- The sequence of all quotient/remainder calls, in execution order. -/
inductive EuclidTrace (D : EuclidDivider) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | done (a : ℕ) : EuclidTrace D a 0 a []
  | next {a b g : ℕ} {calls : List (ℕ × ℕ)} (hb : 0 < b)
      (tail : EuclidTrace D b (D.run a b).2 g calls) :
      EuclidTrace D a b g ((a,b) :: calls)

/-- Execute Euclid's algorithm using the supplied divider and record its inputs. -/
def euclidRun (D : EuclidDivider) (a b : ℕ) : ℕ × List (ℕ × ℕ) :=
  if _hb : b = 0 then (a, []) else
    let tail := euclidRun D b (D.run a b).2
    (tail.1, (a,b) :: tail.2)
termination_by b
decreasing_by exact (D.spec a b (Nat.pos_of_ne_zero _hb)).2

theorem euclidRun_trace (D : EuclidDivider) (a b : ℕ) :
    EuclidTrace D a b (euclidRun D a b).1 (euclidRun D a b).2 := by
  rw [euclidRun]
  split
  · next h => subst b; exact .done _
  · next h => exact .next (Nat.pos_of_ne_zero h) (euclidRun_trace D b (D.run a b).2)
termination_by b
decreasing_by exact (D.spec a b (by omega)).2

/-- Every legal callback gives the same greatest common divisor. -/
theorem EuclidTrace.result {D : EuclidDivider} {a b g calls} (t : EuclidTrace D a b g calls) :
    g = Nat.gcd a b := by
  induction t with
  | done => simp
  | @next a b g calls hb _ ih =>
    obtain ⟨he, _⟩ := D.spec a b hb
    calc
      g = b.gcd (D.run a b).2 := ih
      _ = (D.run a b).2.gcd b := Nat.gcd_comm _ _
      _ = a.gcd b := by
        conv_rhs => rw [he, Nat.gcd_add_mul_left_left]

/-- When the divisor of a callback is at most its dividend, its remainder
is strictly less than half its dividend. This applies to the second of
every two successive calls, including in an initially unsorted pair. -/
theorem EuclidDivider.twice_remainder_lt (D : EuclidDivider) {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) :
    2 * (D.run a b).2 < a := by
  obtain ⟨he, hr⟩ := D.spec a b hb
  have hq : 0 < (D.run a b).1 := by
    by_contra! h
    have hz : (D.run a b).1 = 0 := by omega
    rw [hz, Nat.mul_zero, Nat.add_zero] at he
    omega
  have hmul := Nat.le_mul_of_pos_right b hq
  omega

private theorem EuclidTrace.calls_nil_or_next {D : EuclidDivider} {a b g calls}
    (t : EuclidTrace D a b g calls) : calls = [] ∨
      ∃ tail, calls = (a,b) :: tail ∧ 0 < b ∧ EuclidTrace D b (D.run a b).2 g tail := by
  cases t with
  | done => exact Or.inl rfl
  | next hb h => exact Or.inr ⟨_, rfl, hb, h⟩

/-- A divisor having at most `k` bits causes at most `2*k` divisions. -/
theorem EuclidTrace.length_le_twice_bits {D : EuclidDivider} {a b g calls}
    (t : EuclidTrace D a b g calls) (k : ℕ) (hbits : b < 2^k) : calls.length ≤ 2*k := by
  induction k generalizing a b g calls with
  | zero =>
    have hz : b = 0 := by simpa using (show b < 1 from hbits)
    subst b
    cases t with
    | done => simp
    | next hb => omega
  | succ k ih =>
    cases t with
    | done => simp
    | @next a b g tail hb rest =>
      rcases rest.calls_nil_or_next with rfl | ⟨_, rfl, hr, rest'⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      ·
        have hlt := D.twice_remainder_lt hr (D.spec a b hb).2.le
        have hbits' : (D.run b (D.run a b).2).2 < 2^k := by
          rw [pow_succ] at hbits
          omega
        have hlen := ih rest' hbits'
        simp only [List.length_cons]
        omega

end Compression
end LinearProgramming
end Optimization
end OAI
