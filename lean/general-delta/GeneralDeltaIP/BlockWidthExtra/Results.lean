import GeneralDeltaChallenges.BlockWidth
import GeneralDeltaIP.TangleClosure.Cut

/-! # Rank bounds for marks outside the forced cells -/

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Binary Module Mark Replication
open scoped Classical

theorem passive : Passive := by
  intro M C _ s V A X dis
  let S := A ∩ s ⁻¹' X
  let f := read (ZMod 2) (fun i : S ↦ (⟨i.val,i.property.1⟩ : A))
  have sub : sectionSpace V A ≤ project V A ⊓ LinearMap.ker f := by
    refine le_inf (sectionSpace_le_project V A) ?_
    intro y hy
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    have sup : Function.support z ⊆ A := by
      intro i hi
      exact not_not.mp fun out ↦ hi (congrFun zero ⟨i,out⟩)
    apply LinearMap.mem_ker.mpr
    funext i
    change z i.val = 0
    by_contra ne
    exact Set.disjoint_left.mp dis i.property.2 ⟨z,hz,sup,i.val,ne,rfl⟩
  have image : (project V A).map f = project V S := by
    rw [project,← Submodule.map_comp]
    rfl
  have rank := finrank_map_add_finrank_inf_ker (project V A) f
  rw [image,← cutOrder_add_finrank_sectionSpace V A] at rank
  apply Nat.le_of_add_le_add_right (b := finrank (ZMod 2) (sectionSpace V A))
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans_eq rank

theorem extra : Extra := by
  intro M C _ s V consistent A B X sub left right
  have outside := passive s V (A ∪ B)ᶜ X
    ((consistent _ _ disjoint_compl_right).mono_left sub)
  rw [cutOrder_compl] at outside
  have union (S T : Set M) : rk V (S ∪ T) ≤ rk V S + rk V T :=
    (Nat.le_add_right ..).trans (finrank_project_submodular V S T)
  have split : s ⁻¹' X = (A ∩ s ⁻¹' X) ∪ (B ∩ s ⁻¹' X) ∪ ((A ∪ B)ᶜ ∩ s ⁻¹' X) := by
    rw [← Set.union_inter_distrib_right,← Set.union_inter_distrib_right,
      Set.union_compl_self,Set.univ_inter]
  rw [split]
  exact (union _ _).trans (Nat.add_le_add
    ((union _ _).trans (Nat.add_le_add (passive s V A X left) (passive s V B X right))) outside)

end GroupOptimization.GeneralDeltaIP.BlockWidth
