import GeneralDeltaIP.TerminalUnblocked.Basic

/-! # Separating two pairs would contradict the four-neighbor condition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem unblocked : Unblocked := by
  intro K _ _ _ N W _ _ X B v h int d large D sub size block
  obtain ⟨A,freeA,ne,less⟩ := block
  let T := roots N W
  let Z := gate X h A
  have few : Z.ncard ≤ 1 := by
    have le : (D ∩ (A ∪ Z)).ncard ≤ D.ncard := Set.ncard_le_ncard Set.inter_subset_left
    exact Nat.le_of_lt_succ (less.trans_le (le.trans_eq size))
  have bound := neighbors X B v h d int.strong
  have rootsA : A ⊆ T := by
    by_contra fail
    obtain ⟨u,hu,no⟩ := Set.not_subset.mp fail
    have incl : A \ T ⊆ free X h := fun _ hx ↦ ⟨(freeA hx.1).1,hx.2⟩
    have low := bound _ incl ⟨u,hu,no⟩
    have cover : gate X h (A \ T) ⊆ D ∪ Z := by
      rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,hi⟩,out⟩
      by_cases mem : i ∈ A
      · have term : i ∈ T := by_contra fun n ↦ out ⟨mem,n⟩
        exact .inl (by_contra fun miss ↦ (freeA mem).2 ⟨term,miss⟩)
      exact .inr ⟨⟨x,⟨hx,j,hj.1,hit⟩,hi⟩,mem⟩
    have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
    omega
  let L := free X h \ Z
  have hn : L.Nonempty := by
    suffices ¬ free X h ⊆ Z by
      obtain ⟨u,hu,miss⟩ := Set.not_subset.mp this
      exact ⟨u,hu,miss⟩
    intro inc
    have le := (freeRank X B v h int d large).trans ((Set.ncard_le_ncard inc).trans few)
    omega
  have low := bound _ Set.sdiff_subset hn
  have mark : (D ∩ (A ∪ Z)).ncard ≤ A.ncard + (Z ∩ T).ncard := by
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_union_le A (Z ∩ T))
    exact fun _ hit ↦ hit.2.imp_right fun hz ↦ ⟨hz,sub hit.1⟩
  have cover : gate X h L ⊆ (T \ A) ∪ (Z \ T) := by
    rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,hi⟩,out⟩
    by_cases root : i ∈ T
    · refine .inl ⟨root,fun ha ↦ hj.2 ⟨⟨x,⟨hx,i,ha,hi⟩,hit⟩,?_⟩⟩
      exact fun mem ↦ hj.1.2 (rootsA mem)
    exact .inr ⟨by_contra (fun miss ↦ out ⟨⟨⟨x,hx,hi⟩,root⟩,miss⟩),root⟩
  have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard Z T
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard T A
  rw [Set.inter_eq_self_of_subset_right rootsA] at total
  have count : T.ncard = 4 := (count_roots N W).trans int.card
  change Z.ncard < (D ∩ (A ∪ Z)).ncard at less
  change 4 ≤ (gate X h L).ncard at low
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
