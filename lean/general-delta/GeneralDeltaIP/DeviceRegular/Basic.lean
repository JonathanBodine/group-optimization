import GeneralDeltaChallenges.DeviceStar

/-! # The three-coordinate parity functional and the free shift -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Function
open scoped Classical

variable {E : Type} {e : Fin 3 → E}

theorem omitOne_apply (e : Fin 3 → E) (x : Bits E) (i : E) :
    omitOne e x i = x i + parity e x * shift e i := rfl

theorem shift_on (e : Fin 3 → E) (j : Fin 3) : shift e (e j) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self j) _

theorem parity_shift (inj : Injective e) : parity e (shift e) = 1 := by
  simp only [parity,shift,Set.indicator,Set.mem_range,inj.eq_iff,exists_eq,ite_true,
    Pi.one_apply,CharTwo.add_self_eq_zero,zero_add]

theorem shift_dot [Fintype E] (inj : Injective e) (x : Bits E) :
    shift e ⬝ᵥ x = parity e x := by
  have eq : (∑ j, x (e j)) = shift e ⬝ᵥ x := by
    refine Fintype.sum_of_injective e inj _ _ ?_ ?_
    · intro i out
      rw [shift,Set.indicator_of_notMem out,zero_mul]
    intro j
    rw [shift_on,one_mul]
  rw [← eq,Fin.sum_univ_three]
  rfl

theorem omitOne_symmetric [Fintype E] (inj : Injective e) (x y : Bits E) :
    omitOne e x ⬝ᵥ y = x ⬝ᵥ omitOne e y := by
  change (x + parity e x • shift e) ⬝ᵥ y = x ⬝ᵥ (y + parity e y • shift e)
  rw [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_comm x (shift e),shift_dot inj,shift_dot inj,smul_eq_mul,smul_eq_mul,mul_comm]

end GroupOptimization.GeneralDeltaIP.Device
