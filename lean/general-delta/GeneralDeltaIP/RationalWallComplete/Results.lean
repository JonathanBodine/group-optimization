import GeneralDeltaChallenges.RationalWallLift
import GeneralDeltaIP.Replication.Read

/-! # Reducing tensions and completing a projection with exact cost -/

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Binary Relations Replication Subdivision Saturation Module
open scoped Classical

/-- Flooring the potentials preserves every integral difference. -/
theorem tensionReduction : TensionReduction := by
  intro V I _ _ a z
  ext x
  rw [mem_modTwo]
  constructor
  · rintro ⟨w,⟨p,eq⟩,rfl⟩
    refine ⟨fun v ↦ (⌊p v⌋ : ZMod 2),?_⟩
    funext i
    have step : p (z i) = p (a i) + (w i : ℚ) := by
      have h : p (z i) - p (a i) = (w i : ℚ) := congrFun eq i
      rw [← h,add_sub_cancel]
    change (⌊p (z i)⌋ : ZMod 2) - (⌊p (a i)⌋ : ZMod 2) = (w i : ZMod 2)
    rw [step,Int.floor_add_intCast,Int.cast_add,add_sub_cancel_left]
  rintro ⟨u,rfl⟩
  choose p lift using fun v ↦ ZMod.intCast_surjective (u v)
  refine ⟨fun i ↦ p (z i) - p (a i),⟨fun v ↦ (p v : ℚ),?_⟩,?_⟩
  · funext i
    exact (Int.cast_sub _ _).symm
  funext i
  change ((p (z i) - p (a i) : ℤ) : ZMod 2) = u (z i) - u (a i)
  rw [Int.cast_sub,lift,lift]

/-- Lift only a complement of the old projection in the new one. -/
theorem complete : Complete := by
  intro E I _ _ U f Y inj sub
  let r := read (ZMod 2) f
  have onto : Function.Surjective r := by
    intro x
    exact ⟨Function.extend f x 0,funext fun i ↦ inj.extend_apply x 0 i⟩
  obtain ⟨g,inv⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let P := copies U f
  obtain ⟨W,compl⟩ := Submodule.exists_isCompl P
  let D := W ⊓ Y
  have total : P ⊔ D = Y := by
    refine le_antisymm (sup_le sub inf_le_right) ?_
    intro x hx
    have mem : x ∈ P ⊔ W := compl.sup_eq_top.ge Submodule.mem_top
    obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
    exact Submodule.mem_sup.mpr ⟨p,hp,w,⟨hw,(Y.add_mem_iff_right (sub hp)).mp hx⟩,rfl⟩
  have zero : P ⊓ D = ⊥ := (compl.disjoint.mono_right inf_le_left).eq_bot
  let X := U ⊔ D.map g
  have image : copies X f = Y := by
    change (U ⊔ D.map g).map r = Y
    rw [Submodule.map_sup,← Submodule.map_comp,inv,Submodule.map_id]
    exact total
  have le : U ≤ X := le_sup_left
  refine ⟨X,le,image,le_antisymm ?_ ?_⟩
  · have dim := Submodule.finrank_sup_add_finrank_inf_eq P D
    rw [total,zero,finrank_bot,add_zero] at dim
    have cost := Submodule.finrank_map_le g D
    have rank := Submodule.finrank_sup_add_finrank_inf_eq U (D.map g)
    rw [distance_of_le le,distance_of_le sub]
    change finrank (ZMod 2) ↥(U ⊔ D.map g) - finrank (ZMod 2) U ≤
      finrank (ZMod 2) Y - finrank (ZMod 2) P
    rw [dim,Nat.add_sub_cancel_left,Nat.sub_le_iff_le_add,add_comm]
    exact ((Nat.le_add_right _ _).trans_eq rank).trans (Nat.add_le_add_left cost _)
  rw [← image]
  exact distance_map_le U X r

end GroupOptimization.GeneralDeltaIP.RationalWall
