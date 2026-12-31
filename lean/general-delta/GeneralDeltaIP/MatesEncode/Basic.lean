import GeneralDeltaChallenges.MatesEncode
import GeneralDeltaIP.SignalEndRules.Results

/-! # Recovering terminal data from a representative and a balanced residual -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Signal Relations Border
open scoped Classical

variable {S T : Type} [Fintype T] {n : ℕ}

private theorem add_defect (P : Road n S T) (M : Matching n)
    (x y : Bits (Fin (n+1))) : defect P M (x+y) = defect P M x + defect P M y := by
  have sum := (endRules P).1 x y 0 0
  rw [zero_add] at sum
  apply Prod.ext
  · funext i
    simp only [defect,Prod.fst_add,sum,Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  funext s
  simp [defect,evaluate,add_mul,Finset.sum_add_distrib]

theorem buildBook : BuildBook := by
  intro S T _ _ n d P M w f skip describe cover blank
  refine ⟨skip,?_,?_,?_⟩
  · intro t ht i
    have eq : f t = 0 := of_decide_eq_true ht
    have zero := (endRules P).1 0 0 0 0
    rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
    change ends P (f t) 0 i = 0
    rw [eq,zero]
    rfl
  · intro x z
    obtain ⟨t,h⟩ := cover x
    refine ⟨t,(describe _).mpr ⟨x + f t,?_,?_⟩,congrArg Prod.snd h⟩
    · rw [add_defect,h]
      exact Prod.ext (funext fun i ↦ CharTwo.add_self_eq_zero _)
        (funext fun i ↦ CharTwo.add_self_eq_zero _)
    have sum := (endRules P).1 x (f t) z z
    rw [show z + z = 0 from funext fun i ↦ CharTwo.add_self_eq_zero _] at sum
    exact sum
  intro v t z ok
  obtain ⟨y,hy,eq⟩ := (describe _).mp ok
  refine ⟨y + f t,?_,?_,?_⟩
  · have sum := (endRules P).1 y (f t) 0 z
    rw [zero_add,eq] at sum
    change ends P (y + f t) z = v + ends P (f t) z + ends P (f t) z at sum
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at sum
    exact sum.symm
  · have h := add_defect P M y (f t)
    rw [hy,zero_add] at h
    exact congrArg Prod.snd h.symm
  intro zero
  have eq' : y = f t := add_right_cancel (zero.trans (CharTwo.add_self_eq_zero (f t)).symm)
  exact decide_eq_true (blank t (eq' ▸ hy))

end GroupOptimization.GeneralDeltaIP.Mates
