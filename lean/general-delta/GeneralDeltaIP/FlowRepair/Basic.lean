import GeneralDeltaChallenges.FlowRepair
import GeneralDeltaIP.FlowRoots.Basic

/-! # Same-key offers and reduced costs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

def reduced (J : Instance G) (i : Fin J.s) (j : Fin (J.T i).size) :=
  J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) - J.q.price ⬝ᵥ J.contrib i j

def offers (J : Instance G) (t : ℚ) (i : Fin J.s) (g : G) :=
  ∃ j, J.move i j = 0 ∧ J.shift i j = g ∧ (J.reduced i j : ℚ) ≤ t

def baseline (J : Instance G) (t : ℚ) (H : AddSubgroup G) (i : Fin J.s) :=
  ∀ g, J.offers t i g → g ∈ H

theorem emit_zero {n} (A : Path n) : emit A 0 = 0 := by simp [emit]

theorem emit_add {n} (A : Path n) (x y : Triple) :
    emit A (x+y) = emit A x + emit A y := by simp [emit,add_smul,sum_add_distrib]

theorem emit_sub {n} (A : Path n) (x y : Triple) :
    emit A (x-y) = emit A x - emit A y := by simp [emit,sub_smul,sum_sub_distrib]

theorem emit_sum {n} (A : Path n) (S : Finset E) (v : E → Triple) :
    emit A (∑ i ∈ S, v i) = ∑ i ∈ S, emit A (v i) := by
  induction S using Finset.induction_on with
  | empty => simp [emit_zero]
  | insert _ _ h ih => rw [sum_insert h,sum_insert h,emit_add,ih]

variable {i : Fin J.s} {j : Fin (J.T i).size}

omit [AddCommGroup G] in
@[simp] theorem move_self (J : Instance G) (i) : J.move i (J.x i) = 0 := by simp [move]
@[simp] theorem shift_self (J : Instance G) (i) : J.shift i (J.x i) = 0 := by simp [shift]
omit [AddCommGroup G] in
@[simp] theorem contrib_self (J : Instance G) (i) : J.contrib i (J.x i) = 0 := by
  simp [contrib,emit_zero]

omit [AddCommGroup G] in
@[simp] theorem reduced_self (J : Instance G) (i) : J.reduced i (J.x i) = 0 := by
  simp [reduced]

theorem reduced_le (h : J.Ready r) (i) (j) : J.reduced i j ≤ J.weight i j := by
  have := h.quoted.nonneg i
  unfold reduced weight
  omega

omit [AddCommGroup G] in
theorem reduced_base (zero : J.move i j = 0) :
    J.reduced i j = J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) := by
  simp [reduced,contrib,zero,emit_zero]

theorem base_nonneg (h : J.Ready r) (zero : J.move i j = 0) : 0 ≤ J.reduced i j := by
  rw [reduced_base zero]
  exact mul_nonneg h.quoted.pos.le (sub_nonneg.mpr
    (h.quoted.le i j (sub_eq_zero.mp zero)))

def net (J : Instance G) (y : J.Word) := ∑ i, J.shift i (y i)
def expense (J : Instance G) (y : J.Word) := ∑ i, J.reduced i (y i)
def effect (J : Instance G) (y : J.Word) := ∑ i, J.contrib i (y i)

theorem net_eq (y : J.Word) : J.net y = mark J.T y - mark J.T J.x := by
  simp [net,shift,mark,sum_sub_distrib]

omit [AddCommGroup G] in
theorem effect_eq (y : J.Word) : J.effect y = total J.A J.T y - total J.A J.T J.x := by
  simp [effect,total,contrib,move,emit_sub,sum_sub_distrib]

omit [AddCommGroup G] in
theorem expense_eq {y : J.Word} (bal : J.effect y = 0) :
    J.expense y = J.excess y := by
  unfold expense reduced excess cost
  rw [sum_sub_distrib,← Finset.mul_sum,← dotProduct_sum,← effect,bal,dotProduct_zero,
    sub_zero,sum_sub_distrib]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
