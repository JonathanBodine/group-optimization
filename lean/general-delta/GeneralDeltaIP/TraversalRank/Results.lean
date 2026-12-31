import GeneralDeltaChallenges.TraversalCuts
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Saturation.Extension

/-! # Potential decompositions and cut ranks -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Relations Binary Module WallGraph Clique
open scoped Classical

variable {E V : Type}

theorem fixed_mem (a b : E → V) (X : Set E) (x : Bits V) :
    x ∈ fixedSpace a b X ↔ x ∈ resting a b X := by
  rw [fixedSpace,LinearMap.mem_ker]
  have bit : ∀ i j : ZMod 2, i + j = 0 ↔ i = j := by decide
  constructor
  · intro h e he
    exact (bit ..).mp (congrFun h ⟨e,he⟩)
  intro h
  exact funext fun e ↦ (bit ..).mpr (h e e.property)

theorem resolveIff : ResolveIff := by
  intro E V a b X Y D
  constructor
  · intro h z
    obtain ⟨x,hx,y,hy,eq⟩ := h z
    exact ⟨x+y,Submodule.mem_sup.mpr
      ⟨x,(fixed_mem ..).mpr hx,y,(fixed_mem ..).mpr hy,rfl⟩,eq⟩
  intro h z
  obtain ⟨w,hw,eq⟩ := h z
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨x,(fixed_mem ..).mp hx,y,(fixed_mem ..).mp hy,eq⟩

variable [Fintype V]

private theorem rank_fixed (a b : E → V) (X : Set E) :
    finrank (ZMod 2) (project (graph a b) X) + finrank (ZMod 2) (fixedSpace a b X) =
      Fintype.card V := by
  rw [project,graph,← LinearMap.range_comp,fixedSpace,LinearMap.finrank_range_add_finrank_ker,
    finrank_pi]

/-- When the two sides cover the edges, the common fixed potentials
are precisely those with zero gradient on the entire graph. -/
private theorem rank_union (a b : E → V) (X Y : Set E) (cover : X ∪ Y = Set.univ) :
    finrank (ZMod 2) (sumSpace a b X Y) + finrank (ZMod 2) (LinearMap.ker (cuts a b)) =
      finrank (ZMod 2) (fixedSpace a b X) + finrank (ZMod 2) (fixedSpace a b Y) := by
  have eq : fixedSpace a b X ⊓ fixedSpace a b Y = LinearMap.ker (cuts a b) := by
    ext x
    simp only [Submodule.mem_inf,fixedSpace,LinearMap.mem_ker,LinearMap.comp_apply]
    constructor
    · rintro ⟨left,right⟩
      funext e
      have hit : e ∈ X ∪ Y := cover.symm ▸ Set.mem_univ e
      exact hit.elim (fun h ↦ congrFun left ⟨e,h⟩) (fun h ↦ congrFun right ⟨e,h⟩)
    intro h
    simp only [h,map_zero,and_self]
  rw [sumSpace,← eq,Submodule.finrank_sup_add_finrank_inf_eq]

theorem resolveRank : ResolveRank := by
  intro E V _ _ a b X
  have total : finrank (ZMod 2) (graph a b) + finrank (ZMod 2) (LinearMap.ker (cuts a b)) =
      Fintype.card V := by
    rw [graph,LinearMap.finrank_range_add_finrank_ker,finrank_pi]
  unfold orderCut
  apply Nat.add_right_cancel (m := Fintype.card V)
  conv_lhs => rhs; rw [← total,add_comm]
  rw [add_add_add_comm,rank_union a b _ _ (Set.union_compl_self X),cutOrder_add_finrank,
    add_comm,add_add_add_comm,rank_fixed,rank_fixed]

/-- Also imposing the next edge on the first side costs at most one
dimension. The space of potentials fixed on both sides does not change. -/
theorem resolveNext : ResolveNext := by
  intro E V _ _ a b X e
  have cover : insert e X ∪ Xᶜ = Set.univ := by
    rw [Set.insert_union,Set.union_compl_self,Set.insert_eq_of_mem (Set.mem_univ _)]
  have := rank_union a b X Xᶜ (Set.union_compl_self X)
  have := rank_union a b (insert e X) Xᶜ cover
  have := rank_fixed a b X
  have := rank_fixed a b (insert e X)
  have := Saturation.finrank_project_insert_le (graph a b) X e
  have := resolveRank a b X
  omega

end GroupOptimization.GeneralDeltaIP.Traversal
