import GeneralDeltaChallenges.CliqueForest
import GeneralDeltaIP.GridMaximum.Results
import GeneralDeltaIP.GridPoints.Basic
import GeneralDeltaIP.WingCost.Basic

/-! # Forests as independent coordinates of a cut space -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Binary Mark Module
open scoped Classical

theorem findForest : FindForest := by
  intro I M _ _ a b J
  let V := LinearMap.range (cuts a b)
  obtain ⟨F,sub,span,free⟩ := Grid.Maximum.basis V ∅ J
  simp only [Set.empty_union,Grid.rank_empty,zero_add] at span free
  refine ⟨F,sub,?_,?_⟩
  · have full : project V F = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact free
    intro d
    obtain ⟨_,⟨p,rfl⟩,eq⟩ := mem_project.mp
      (show restrictCoords (ZMod 2) F d ∈ project V F from full.ge Submodule.mem_top)
    exact ⟨p,fun e he ↦ (congrFun eq ⟨e,he⟩).symm⟩
  intro p agree e he
  have mem : e ∈ Grid.hull V F :=
    le_antisymm ((Linking.mono V (Set.insert_subset he sub)).trans_eq span.symm)
      (Linking.mono V (Set.subset_insert _ _))
  have pin : cuts a b p ∈ center V F := by
    refine Wing.mem_center_iff.mpr ⟨⟨p,rfl⟩,?_⟩
    intro i hi
    change p (a i) + p (b i) = 0
    rw [agree i hi,CharTwo.add_self_eq_zero]
  have zero : p (a e) + p (b e) = 0 := (Grid.mem_hull V F e).mp mem _ pin
  exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)

end GroupOptimization.GeneralDeltaIP.Clique
