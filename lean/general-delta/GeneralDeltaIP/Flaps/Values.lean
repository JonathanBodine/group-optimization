import GeneralDeltaChallenges.Flaps

/-! # Relative potentials on the nodes of a flap -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations

theorem relatives : Relatives := by
  intro E C V D
  have root (c) : read D c (D.root c) = 0 := by simp [read]
  have rel (c) (x) (hx : x ∈ D.nodes c) (h : C → Bits V) :
      read D c x (input D h) = h c x + h c (D.root c) := by
    by_cases eq : x = D.root c
    · rw [eq,root,LinearMap.zero_apply,CharTwo.add_self_eq_zero]
    rw [read,dite_eq_left ⟨hx,eq⟩]
    rfl
  refine ⟨?_,rel,?_⟩
  · intro z
    funext i
    obtain ⟨⟨c,x⟩,hi⟩ := i
    change read D c x z + read D c (D.root c) z = _
    rw [root,LinearMap.zero_apply,add_zero,read,dite_eq_left hi]
    rfl
  intro c x hx y hy h
  rw [pair,LinearMap.add_apply,rel c x hx,rel c y hy,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

end GroupOptimization.GeneralDeltaIP.Flaps
