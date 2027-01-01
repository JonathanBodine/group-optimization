import GeneralDeltaIP.Paper6.BalanceBounds

/-! # The shortened instance has binary length polynomial in dimensions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

open Certificates RationalTape TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}

variable {N : Ω → ℕ}

theorem growTime (hm : Time N m) : Time N (fun i ↦ grow (m i)) :=
  hm.add (((Small.const 2).mul hm).mul hm)

theorem boundTime (k : ℕ) (hm : Time N m) : Time N (fun i ↦ bound k (m i)) := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih => exact ih (growTime hm)

theorem factorial_width (a : ℕ) : a.factorial.size ≤ a*a+1 := by
  refine Nat.size_le.mpr ((Nat.factorial_le_pow a).trans_lt (Nat.size_le.mp ?_))
  exact (Nat.size_pow_le a a).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_self _)) _)

theorem dilationTime (k : ℕ) (hm : Time N m) :
    Time N (fun i ↦ (dilation k (m i)).size) := by
  induction k generalizing m with
  | zero => exact Small.const (Nat.size 1)
  | succ k ih =>
    refine ((((hm.mul hm).add (.const 1))).add (ih (growTime hm))).mono fun i ↦ ?_
    exact (Nat.size_mul_le _ _).trans (Nat.add_le_add_right (factorial_width _) _)

theorem budget {p g} (ok : ∀ i, Valid (J i).A (J i).T p)
    (h : Time N (fun i ↦ (J i).size)) :
    Time N (fun i ↦ ((J i).short g).input.words + ((J i).short g).input.width) := by
  have w : Time N (fun i ↦ (J i).width) :=
    (h.add (.const 1)).mono fun i ↦ by unfold Task.width Task.size; omega
  have s : Time N (fun i ↦ (J i).s) := h.mono fun i ↦ by unfold Task.size; omega
  have e : Time N (fun i ↦ (J i).entries) := (s.add (.const 1)).mul w
  have c : Time N (fun i ↦ (J i).cap) := ((Small.const 3).mul w).add (.const 1)
  have r : Time N (fun i ↦ (J i).radius) := (s.mul ((Small.const 3).mul w)).add (.const 1)
  have lim : Time N (fun i ↦ (J i).cutoff g) :=
    (e.mul (boundTime (27*g) c)).add (.const 1)
  have b : Time N (fun i ↦ (J i).bits g) :=
    ((((Small.const 5).add w).add r).add (dilationTime (27*g) c)).add (radixTime e lim)
  exact (Task.words (A := fun i ↦ (J i).short g) h).add
    (b.mono fun i ↦ (J i).short_width (g := g) (ok i))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
