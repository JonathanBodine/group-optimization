import TrimodularIP.RecoveryCode.Weights

/-! # Integer quotient candidate and exact consistency check

Solve the square subsystem on the chosen row basis by the adjugate.
Testing all slacks for the resulting integer quotient checks consistency
and divisibility together.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

def numerator (h : Y.Admissible) := (basis h).adjugate *ᵥ (-offset h)

def candidate (h : Y.Admissible) : Vec ℤ n := fun j ↦ numerator h j / (basis h).det

def consistent (Y : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (x : Vec ℤ n) :=
  (∀ i, Y.bits x i = 0) ∧ t ≤ w ⬝ᵥ x

theorem candidate_eq (h : Y.Admissible) (hy : ∀ i, i ∈ Y.fixed)
    (hx : Y.Feasible (realVec x)) : candidate h = x := by
  have hs : slacks h x = 0 := by
    ext i
    have e := hx.2 (order h i) (hy _)
    rw [slack_bits] at e
    exact Int.cast_eq_zero.mp e
  have hb : basis h *ᵥ x = - offset h := by
    unfold slacks at hs
    rw [add_comm] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (basis h).det ≠ 0 := block_det _
  ext j
  rw [candidate,numerator,← hb,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
    Pi.smul_apply,smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ hd

theorem consistent_qualifies {T} (h : Fixing w t T X Y) (he : consistent Y w t x) :
    X.Qualifies w t x := by
  refine h.back x ⟨⟨fun i ↦ ?_,fun i _ ↦ ?_⟩,he.2⟩
  · rw [slack_bits,he.1,Int.cast_zero]
    exact ⟨le_rfl,zero_le_one⟩
  rw [slack_bits,he.1,Int.cast_zero]

theorem consistent_of_solution (h : Y.Admissible) (hy : ∀ i, i ∈ Y.fixed)
    (hx : Y.Qualifies w t x) : consistent Y w t (candidate h) := by
  rw [candidate_eq h hy hx.1]
  refine ⟨fun i ↦ ?_,hx.2⟩
  have e := hx.1.2 i (hy i)
  rw [slack_bits] at e
  exact Int.cast_eq_zero.mp e

end GroupOptimization.TrimodularIP.UnitBox.Recovery
