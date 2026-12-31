import GeneralDeltaIP.SignedBalanced.Basic

/-! # Closing a family of terminals under simple paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

theorem balancedPart : BalancedPart := by
  intro V _ G D T td quiet
  let good := {B : Set V | B ⊆ D ∧ ∃ p, Colored G T B p}
  have init : T ∈ good := ⟨td,0,colored_start G T⟩
  obtain ⟨B,⟨bd,p,col⟩,big⟩ := Set.exists_max_image good Set.ncard good.toFinite ⟨T,init⟩
  have read := earColor G D T B p quiet bd col
  refine ⟨B,bd,p,col,(earCriterion _ _ _).mpr ?_,?_⟩
  · intro x y b S h sd
    obtain ⟨q,agree,_,_,path⟩ := colorPath G p B x y b S h.1 h.2.2.2.2 (read x y b S h sd)
    have ext : B ∪ S ∈ good := by
      refine ⟨Set.union_subset bd sd,q,col.1.trans Set.subset_union_left,
        fun t ht ↦ (agree (col.1 ht)).trans (col.2.1 t ht),?_⟩
      exact earExtension _ _ _ (col.2.2.congr agree) x y b S ⟨path,h.2⟩
    exact Set.union_subset_iff.mp
      (Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ ext)).ge |>.2
  intro x hx y hy b edge
  exact read x y b {x,y} ⟨Path.edge edge,hx,hy,G.ne edge,Set.inter_subset_left⟩
    (Set.insert_subset (bd hx) (Set.singleton_subset_iff.mpr (bd hy)))

end GroupOptimization.GeneralDeltaIP.Signed
