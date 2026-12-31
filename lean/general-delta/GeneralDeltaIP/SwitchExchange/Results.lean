import GeneralDeltaChallenges.SwitchStar

/-! # Exchanging the two ends of independently movable pairs -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Finset
open scoped Classical

/-- In the reference assignment only the second endpoint of each pair
belongs to its named branch. Flipping a pair replaces that contribution
by the first endpoint's contribution, leaving every other site fixed. -/
theorem exchange : Exchange := by
  rintro E V I J R _ _ a z A x g inj ⟨base,move⟩
  obtain ⟨ref,_,fixed,initial⟩ := move Prod.snd
  refine ⟨grouped A ref,fun b ↦ ?_⟩
  let pick : R × Bool → Bool := fun p ↦ if b p.1 = 0 then p.2 else !p.2
  obtain ⟨t,star,same,chosen⟩ := move pick
  refine ⟨t,star,fun i j ↦ ?_⟩
  let changeAt (v : V) :=
    (if t v = some j then A i v else 0) - (if ref v = some j then A i v else 0)
  have restrict : (∑ p, changeAt (x p)) = grouped A t i j - grouped A ref i j := by
    rw [grouped,grouped,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ (fun _ ↦ rfl)
    intro v off
    rw [same v off,fixed v off,sub_self]
  rw [add_comm,← sub_eq_iff_eq_add,← restrict,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b h) with bit|bit <;>
    by_cases branch : g h = j <;>
      simp [changeAt,chosen,initial,pick,bit,branch]

end GroupOptimization.GeneralDeltaIP.Switch
