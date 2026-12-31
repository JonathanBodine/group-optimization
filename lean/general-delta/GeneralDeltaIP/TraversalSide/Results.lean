import GeneralDeltaIP.TraversalSide.Basic
import GeneralDeltaIP.TraversalMesh.Results
import GeneralDeltaIP.TraversalCuts.Results
import GeneralDeltaIP.TraversalRank.Results
import GeneralDeltaIP.TraversalContact.Results

/-! # The color of the common component persists at the next prefix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

theorem shared : Shared := shared_of_compare compareOn

theorem pass : Pass := pass_of_compare compareOn

theorem eitherSide : EitherSide := eitherSide_of_shared cleanTwo shared pass

theorem oneCut : OneCut := oneCut_of_rank resolveIff resolveRank

theorem bothCuts : BothCuts := bothCuts_of_rank resolveIff resolveRank resolveNext

theorem sideChange_of_zero (zero : ZeroStep) : SideChange := by
  rintro E V _ _ a b L P X e w mesh nl np off left right ⟨K,nk,next⟩
  obtain ⟨D,nd,joint,⟨A,ad,na,old⟩,B,bd,nb,new⟩ := bothCuts a b X e w left right
  have now : carrier a b (insert e X) L B := by
    rcases eitherSide a b L P _ _ B mesh (Set.union_compl_self _) new
        (by omega) (by omega) with h|h
    · exact h
    have num := (Set.ncard_union_le K B).trans (Nat.add_le_add nk nb)
    exact (opposite a b L _ _ (K ∪ B) mesh.left mesh.across (Set.union_compl_self _)
      (new.weaken Set.subset_union_right) (by omega)
      (next.weaken Set.subset_union_left) (h.weaken Set.subset_union_right)).elim
  rcases eitherSide a b L P _ _ A mesh (Set.union_compl_self _) old (by omega) (by omega) with h|h
  · exact ⟨A,na,h⟩
  by_cases hz : w = 0
  · have ea : A = ∅ := (Set.ncard_eq_zero).mp (by omega)
    have eb : B = ∅ := (Set.ncard_eq_zero).mp (by omega)
    subst A B
    exact (zero a b L P X e mesh (by omega) (by omega) off old new h now).elim
  have union : insert e X ∪ Xᶜ = Set.univ := by
    ext i
    simp
    tauto
  exact (opposite a b L _ _ D mesh.left mesh.across union joint (by omega)
    (now.weaken bd) (h.weaken ad)).elim

end GroupOptimization.GeneralDeltaIP.Traversal
