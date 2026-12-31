import GeneralDeltaIP.BoxCover.Close

/-! # Signed changes in tags and profits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

variable [Fintype V]

theorem Step.tag_move [AddCommGroup H] (s : Step V) (S : Finset V) (x : V → ℤ) (l : V → H) :
    tag l (x + s.offset S) = tag l x + ∑ i ∈ S, s.orient l i := by
  simp only [tag, Pi.add_apply, add_smul, sum_add_distrib]
  congr 1
  simp only [Step.offset,ite_smul,zero_smul,← sum_filter]
  refine sum_congr (by simp) fun i _ ↦ ?_
  simp only [Step.orient,act]
  split <;> simp

theorem Step.profit_move (s : Step V) (S : Finset V) (w : V → ℤ) :
    w ⬝ᵥ s.offset S = ∑ i ∈ S, s.orient w i := by
  simp only [dotProduct,Step.offset, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr (by simp) fun i _ ↦ ?_
  simp [act,Step.orient]

theorem Step.back_profit (s : Step V) (S : Finset V) (w : V → ℤ) :
    profit w (fun i ↦ -(s.offset S i : ℚ)) = -((∑ i ∈ S, s.orient w i : ℤ) : ℚ) := by
  rw [← s.profit_move]
  simp [profit, dotProduct, sum_neg_distrib]

theorem Step.split_profit (s : Step V) (w : V → ℤ) (v : V → ℚ) :
    profit w v = profit w (s.still v) + profit (s.orient w) (s.moving v) := by
  unfold profit
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s.D
  · cases h : s.dir i <;> simp [Step.still, Step.moving, Step.orient, act, hi, h]
  simp [Step.still,Step.moving,hi]

end GroupOptimization.GeneralDeltaIP.Stable.Box
