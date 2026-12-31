import GeneralDeltaChallenges.SwitchBorder

/-! # A strip switch changes only its own column -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Finset Matrix
open scoped Classical

theorem changes : Changes := by
  rintro E F V W J _ _ a z l r o q x u inj ⟨_,_,fixed,chosen⟩ A b i j
  change (collect A (u b) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 =
    (collect A (u 0) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 + _
  rw [dotProduct_single,dotProduct_single,mul_one,mul_one,Function.comp_apply,
    Function.comp_apply,add_comm,← sub_eq_iff_eq_add]
  let changeAt (v : V) :=
    (if u b v = Sum.inr j then A i v else 0) - (if u 0 v = Sum.inr j then A i v else 0)
  have restrict : (∑ k, changeAt (x k)) =
      collect A (u b) i (.inr j) - collect A (u 0) i (.inr j) := by
    rw [collect,collect,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ ?_
    · intro v off
      rw [fixed b v off,sub_self]
    intro k
    by_cases h : b k = 0 <;> simp [changeAt,chosen,h]
  rw [← restrict,Fintype.sum_eq_single j]
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b j) with bit|bit <;>
      simp [changeAt,chosen,bit]
  intro k ne
  by_cases bit : b k = 0 <;> simp [changeAt,chosen,bit,ne]

end GroupOptimization.GeneralDeltaIP.Switch
