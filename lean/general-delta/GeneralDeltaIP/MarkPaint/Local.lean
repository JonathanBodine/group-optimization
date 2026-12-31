import GeneralDeltaChallenges.MarkPaint
import GeneralDeltaIP.Binary.Duality

/-! # Reading one painted pair of triples -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Paint

open Matrix

abbrev Triple := Fin 3 → ZMod 2

theorem diff_sum (a : Triple) : differences a 2 = differences a 0 + differences a 1 :=
  (by decide : ∀ u v w : ZMod 2, v + w = (u + v) + (u + w)) (a 0) (a 1) (a 2)

theorem diff_shift (a : Triple) (z : ZMod 2) :
    differences (voltage true a z) = differences a := by
  have h : ∀ u v w : ZMod 2, (u + w) + (v + w) = u + v := by decide
  funext j
  fin_cases j <;> simp [voltage,differences,h]

theorem direct (b : Bool) (x y : Triple) :
    (∃ (a : Triple) (u z : ZMod 2), (∀ j, x j = voltage false a u j) ∧
      (∀ j, y j = voltage b a z j)) ↔
    x 2 = x 0 + x 1 ∧ ∀ j, x j = decode b y j := by
  constructor
  · rintro ⟨a,u,z,hx,hy⟩
    rw [funext hx,funext hy]
    refine ⟨diff_sum a,fun j ↦ ?_⟩
    cases b
    · rfl
    exact congrFun (diff_shift a z).symm j
  rintro ⟨ht,h⟩
  cases b
  · have eq : x = y := funext h
    subst y
    have rep : x = differences ![0,x 0,x 1] := by
      funext j
      fin_cases j <;> simp [differences,ht]
    exact ⟨_,0,0,congrFun rep,congrFun rep⟩
  exact ⟨y,0,0,h,fun j ↦ (add_zero _).symm⟩

theorem shift_dot (a x : Triple) (u : ZMod 2) :
    voltage true a u ⬝ᵥ x = a ⬝ᵥ x + u * ((1 : Triple) ⬝ᵥ x) := by
  have eq : voltage true a u = a + u • (1 : Triple) := by
    funext j
    simp [voltage]
  rw [eq, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem diff_dot (a y : Triple) (z : ZMod 2) :
    voltage false a z ⬝ᵥ y = a ⬝ᵥ differences y := by
  simp [voltage,differences,dotProduct,Fin.sum_univ_succ]
  ring

theorem parity (x : Triple) : (1 : Triple) ⬝ᵥ x = 0 ↔ x 2 = x 0 + x 1 := by
  simp [dotProduct,Fin.sum_univ_succ]
  exact (by decide : ∀ a b c : ZMod 2, a + (b + c) = 0 ↔ c = a + b) _ _ _

theorem orthogonal (b : Bool) (x y : Triple) :
    (∀ (a : Triple) (u z : ZMod 2),
      voltage true a u ⬝ᵥ x + voltage b a z ⬝ᵥ y = 0) ↔
    x 2 = x 0 + x 1 ∧ ∀ j, x j = decode (!b) y j := by
  constructor
  · intro h
    constructor
    · apply (parity x).mp
      have t := h 0 1 0
      cases b <;> simpa [shift_dot,diff_dot] using t
    intro j
    have t := h (Pi.single j 1) 0 0
    apply (by decide : ∀ r s : ZMod 2, r + s = 0 → r = s)
    cases b <;> simpa [shift_dot,diff_dot,single_dotProduct,decode] using t
  rintro ⟨ht,h⟩ a u z
  rw [shift_dot,(parity x).mpr ht,mul_zero,add_zero]
  cases b
  · rw [diff_dot,show x = differences y from funext h]
    exact CharTwo.add_self_eq_zero _
  · have eq : y = x := (funext h).symm
    rw [shift_dot,eq,(parity x).mpr ht,mul_zero,add_zero]
    exact CharTwo.add_self_eq_zero _

end GroupOptimization.GeneralDeltaIP.Mark.Paint
