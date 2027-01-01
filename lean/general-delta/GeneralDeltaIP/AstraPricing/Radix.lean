import GeneralDeltaChallenges.AstraPricing
import GeneralDeltaIP.Paper1.Radix

/-! # Affine radix refinement at the supplied lower endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}

def offset (J : Job k) : ℤ := 1 - J.Q^J.n * J.low - ∑ i, J.Q^i.val * J.l i

theorem affine (J : Job k) (x : J.Point) : J.profit x = J.offset + J.c ⬝ᵥ x := by
  simp only [profit,offset,c,dotProduct,add_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem posQ (J : Job k) : 0 < J.Q := by
  exact add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun i _ ↦ sub_nonneg.mpr (J.ordered i))

theorem floor_le (h : x ∈ Set.Icc J.l J.u) : J.low ≤ J.p ⬝ᵥ x := by
  refine sum_le_sum fun i _ ↦ ?_
  rcases le_total 0 (J.p i) with p|p
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (h.1 i) p)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_left (h.2 i) p)

theorem range_digit (h : x ∈ Set.Icc J.l J.u) (i : Fin J.n) :
    0 ≤ (x-J.l) i ∧ (x-J.l) i < (J.Q.toNat : ℤ) := by
  have ht := single_le_sum (f := fun i ↦ J.u i - J.l i)
    (fun j _ ↦ sub_nonneg.mpr (J.ordered j)) (mem_univ i)
  have u : x i ≤ J.u i := h.2 i
  have l : J.l i ≤ x i := h.1 i
  simp only [Q,Pi.sub_apply]
  omega

theorem bounds (h : x ∈ Set.Icc J.l J.u) :
    1 + J.Q^J.n * (J.p ⬝ᵥ x - J.low) ≤ J.profit x ∧
    J.profit x < 1 + J.Q^J.n * (J.p ⬝ᵥ x - J.low + 1) := by
  have a := J.posQ
  have t := Paper.S1.Radix.digit_bounds (x := x-J.l) (Q := J.Q.toNat)
    (by omega) (range_digit h)
  simp only [Paper.S1.Radix.tail,Pi.sub_apply,Int.toNat_of_nonneg a.le] at t
  rw [profit,mul_add _ _ 1,mul_one]
  omega

theorem positive (h : x ∈ Set.Icc J.l J.u) : 0 < J.profit x :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg (by decide)
    (mul_nonneg (pow_nonneg J.posQ.le _) (sub_nonneg.mpr (floor_le h)))) (bounds h).1

theorem compare {y : J.Point} (hx : x ∈ Set.Icc J.l J.u) (hy : y ∈ Set.Icc J.l J.u)
    (hp : J.profit x ≤ J.profit y) : J.p ⬝ᵥ x ≤ J.p ⬝ᵥ y := by
  by_contra! h
  exact ((bounds hy).2.not_ge (le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by omega) (pow_nonneg J.posQ.le _))) ((bounds hx).1.trans hp)))

theorem recover (h : x ∈ Set.Icc J.l J.u) (e : A.value = J.profit x) : J.decode A = x := by
  have d : (0:ℚ) < A.d := by exact_mod_cast A.pos
  have ee : A.z = J.profit x * A.d := by exact_mod_cast (div_eq_iff d.ne').mp e
  funext j
  have a := J.posQ
  have t := Paper.S1.Radix.recover (x := x-J.l) (Q := J.Q.toNat)
    (by omega) (range_digit h) (J.p ⬝ᵥ x - J.low) j
  simp only [Paper.S1.Radix.tail,Pi.sub_apply,Int.toNat_of_nonneg a.le] at t
  rw [decode,ee,Int.mul_ediv_cancel _ A.pos.ne',profit,add_assoc,add_sub_cancel_left,
    add_comm (_ * _) (∑ _, _),t]
  omega

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
