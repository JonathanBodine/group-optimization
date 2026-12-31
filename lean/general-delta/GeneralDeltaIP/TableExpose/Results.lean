import GeneralDeltaChallenges.TableCut
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.TableLimits.Results

/-! # Completing a linkage to a common set of spanning pins

After eliminating the free labels, the linking bound uses the rank of
the surviving labels. Extending one side by a relative basis preserves
that bound, since the increase in total rank is at most the increase
on the other side.
-/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Relations Mark Module Grid Grid.Maximum

variable {E : Type} [Fintype E] {U : Space E} {P S T H : Set E} {m : ℕ}

private theorem empty_rank (U : Space E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Capacity.card U ∅)

private theorem start (lo : Lower U P S T m) :
    ∃ H ⊆ P, Attains U S T H m := by
  have bound : Linking.Bound U S T P ∅ m := by
    intro A C sa tc _ _ cover
    have left : S ∪ (P ∩ A) ⊆ A := Set.union_subset sa Set.inter_subset_right
    have right : T ∪ (P \ (P ∩ A)) ⊆ C := by
      refine Set.union_subset tc ?_
      exact fun _ hi ↦ (cover hi.1).resolve_left (fun ha ↦ hi.2 ⟨hi.1,ha⟩)
    have rank : rk U (S ∪ T ∪ (P ∪ ∅)) ≤ finrank (ZMod 2) U := finrank_project_le U _
    rw [empty_rank,add_zero,add_comm]
    exact (Nat.add_le_add_right rank m).trans ((lo _ Set.inter_subset_left).trans
      (Nat.add_le_add (Linking.mono U left) (Linking.mono U right)))
  obtain ⟨H,sub,h⟩ := bound.finish
  rw [Set.union_empty] at sub
  refine ⟨H,sub,?_⟩
  have ok := h (S ∪ H) (T ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at ok

private theorem fill (full : Spans U (P ∪ S)) (sub : H ⊆ P) (att : Attains U S T H m) :
    ∃ J ⊆ P, H ⊆ J ∧ Attains U S T J m ∧ Spans U (S ∪ J) := by
  obtain ⟨A,inside,eq,inc⟩ := basis U (S ∪ H) P
  refine ⟨H ∪ A,Set.union_subset sub inside,Set.subset_union_left,?_,?_⟩
  · have pins := (Capacity.subadd U H A).trans (Nat.add_le_add_left (Capacity.card U A) _)
    have gain := rank_gain U A (show T ∪ H ⊆ S ∪ T ∪ H from
      Set.union_subset_union_left _ Set.subset_union_right)
    unfold Attains at *
    rw [← Set.union_assoc,← Set.union_assoc S,← Set.union_assoc T]
    omega
  unfold Spans at *
  rw [← Set.union_assoc,eq,Set.union_assoc,Set.union_eq_self_of_subset_left sub,
    Set.union_comm,full]

theorem expose : Expose := by
  rintro E _ U P S T m left right ⟨lo,D,sub,tight⟩
  obtain ⟨H,inside,att⟩ := start lo
  obtain ⟨J,js,_,att',sj⟩ := fill left inside att
  obtain ⟨L,ls,jl,ok,tl⟩ := fill right js att'.swap
  obtain ⟨B,bs,span,ind⟩ := basis U ∅ L
  simp only [Set.empty_union] at span ind
  rw [empty_rank,zero_add] at ind
  have sl : Spans U (S ∪ L) := by
    refine le_antisymm (finrank_project_le U _) ?_
    exact sj.ge.trans (Linking.mono U (Set.union_subset_union_right _ jl))
  have keep (X : Set E) (h : Spans U (X ∪ L)) : Spans U (X ∪ B) := by
    have gain := rank_gain U X bs
    rw [Set.union_comm L,Set.union_comm B,span] at gain
    unfold Spans at *
    exact le_antisymm (finrank_project_le U _) (by omega)
  have total : Spans U (T ∪ S ∪ L) := by
    refine le_antisymm (finrank_project_le U _) ?_
    exact sl.ge.trans (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_right))
  unfold Attains at ok
  rw [show rk U (T ∪ S ∪ L) = _ from total,show rk U (T ∪ L) = _ from tl,
    show rk U (S ∪ L) = _ from sl] at ok
  have showB : Shows U P S T (finrank (ZMod 2) U - rk U B) B :=
    ⟨bs.trans ls,ind,by omega,keep _ sl,keep _ tl⟩
  have limit := converse U P S T B _ showB D sub
  rw [tight] at limit
  exact ⟨B,by rwa [show m = finrank (ZMod 2) U - rk U B by omega]⟩

end GroupOptimization.GeneralDeltaIP.TableCut
