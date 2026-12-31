import GeneralDeltaChallenges.Angular
import GeneralDeltaIP.WallGraphSector.Results

/-! # Sending binary edge vectors and detecting their connected supports -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open Relations WallGraph Traversal
open scoped Classical

theorem send : Send := by
  intro E V _ a b A tied x hx y hy
  let S := {v | ∃ z, Sends a b z x v ∧ Inside a b z A}
  have start : x ∈ S := by
    refine ⟨0,?_,?_⟩
    · intro w
      rw [dotProduct_zero,CharTwo.add_self_eq_zero]
    · exact fun _ h ↦ (h rfl).elim
  apply Tied.closed tied S hx start _ hy
  rintro u hu ⟨z,hz,inside⟩ v hv ⟨e,_,edge⟩
  refine ⟨z + Pi.single e 1,?_,?_⟩
  · intro w
    have step : Clique.cuts a b w e = w u + w v := by
      change w (a e) + w (b e) = _
      rcases edge with ⟨l,r⟩ | ⟨l,r⟩
      · rw [l,r]
      · rw [l,r,add_comm]
    rw [dotProduct_add,hz,dotProduct_single,mul_one,step,← add_assoc,
      add_assoc (w x),CharTwo.add_self_eq_zero,add_zero]
  · intro i hit
    by_cases eq : i = e
    · subst i
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hu,hv⟩
      · exact ⟨hv,hu⟩
    · exact inside i (by simpa only [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] using hit)

theorem follow : Follow := by
  intro E V _ a b z x y sends
  let X := {e | z e ≠ 0}
  let A := sector a b X Set.univ {x}
  have seed : Tied a b X {x} := by
    rintro w _ _ rfl _ rfl
    rfl
  have component := makeComponent a b X Set.univ {x} (Set.subset_univ _) seed
  have hx : x ∈ A := component.contains (Set.mem_singleton _)
  refine ⟨A,component.tied,hx,?_⟩
  by_contra hy
  let w : Bits V := fun v ↦ if v ∈ A then 1 else 0
  have zero : Clique.cuts a b w ⬝ᵥ z = 0 := by
    refine Finset.sum_eq_zero ?_
    intro e _
    by_cases h : z e = 0
    · rw [h,mul_zero]
    have step : Adj a b X (a e) (b e) := ⟨e,h,.inl ⟨rfl,rfl⟩⟩
    have eq : a e ∈ A ↔ b e ∈ A :=
      ⟨fun ha ↦ component.extend _ ha _ trivial step,
       fun hb ↦ component.extend _ hb _ trivial step.flip⟩
    change (w (a e) + w (b e)) * z e = 0
    simp only [w,eq,CharTwo.add_self_eq_zero,zero_mul]
  rw [sends w] at zero
  simp [w,hx,hy] at zero

end GroupOptimization.GeneralDeltaIP.Angular
