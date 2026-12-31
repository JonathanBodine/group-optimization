import GeneralDeltaChallenges.BoxGeometry
import Mathlib.Algebra.Order.Floor.Ring

/-! # An integral tangent direction detecting the half-grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)

namespace Residue

/-- Compare the two fractional parts so that opposite signs exchange the tests. -/
def step (x : ℚ) : ℤ :=
  if Int.fract x < Int.fract (-x) then 1 else
  if Int.fract (-x) < Int.fract x then -1 else 0

theorem bound (x : ℚ) : |step x| ≤ 1 := by
  unfold step
  split_ifs <;> norm_num

theorem neg (x : ℚ) : step (-x) = -step x := by
  unfold step
  rw [neg_neg]
  split_ifs <;> norm_num
  linarith

private theorem shift (x : ℚ) (a : ℤ) : step (x + a) = step x := by
  have eq : -(x + (a : ℚ)) = -x + ((-a : ℤ) : ℚ) := by simp [add_comm]
  unfold step
  rw [eq, Int.fract_add_intCast, Int.fract_add_intCast]

theorem cancel {x y : ℚ} {a : ℤ} (h : x + y = a) : step x + step y = 0 := by
  rw [show y = -x + (a : ℚ) by linarith, shift, neg, add_neg_cancel]

theorem half {x : ℚ} {a : ℤ} (h : 2 * x = a) : step x = 0 := by
  rw [two_mul] at h
  have := cancel h
  omega

theorem integral (a : ℤ) : step a = 0 :=
  half (a := 2 * a) (by simp)

theorem twice {x : ℚ} (h : step x = 0) : ∃ t : ℤ, 2 * x = t := by
  have eq : Int.fract x = Int.fract (-x) := by
    unfold step at h
    split_ifs at h <;> first | contradiction | exact le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)
  refine ⟨⌊x⌋ - ⌊-x⌋, ?_⟩
  rw [Int.cast_sub]
  unfold Int.fract at eq
  linarith

variable {V : Type}

theorem signed (z : V → ℚ) (i : Literal V) :
    atLit (lifted (step ∘ z)) i = (step (atLit z i) : ℚ) := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [atLit, act, lifted, neg]

theorem directions (C : System V) (d : Literal V → ℤ) (z : V → ℚ) :
    tangent C d z (lifted (step ∘ z)) ∧ tangent C d z (-(lifted (step ∘ z))) := by
  let v := lifted (step ∘ z)
  have opp (i : Literal V) : atLit (-v) i = -atLit v i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act]
  have un (i) (h : atLit z i = (C.upper i : ℚ)) : atLit v i = 0 := by
    rw [signed, h, integral, Int.cast_zero]
  have pr (i j) (h : atLit z i + atLit z j = (C.bound i j : ℚ)) :
      atLit v i + atLit v j = 0 := by
    rw [signed, signed, ← Int.cast_add, cancel h, Int.cast_zero]
  have aux (i) (h : 2 * atLit z i = (d i : ℚ)) : atLit v i = 0 := by
    rw [signed, half h, Int.cast_zero]
  refine ⟨⟨fun i h ↦ (un i h).le, fun i j _ h ↦ (pr i j h).le, fun i h ↦ (aux i h).le⟩,
    ?_, ?_, ?_⟩
  · intro i h
    rw [opp, un i h, neg_zero]
  · intro i j _ h
    rw [opp, opp, ← neg_add, pr i j h, neg_zero]
  · intro i h
    rw [opp, aux i h, neg_zero]

end Residue

end GroupOptimization.GeneralDeltaIP.Stable.Box
