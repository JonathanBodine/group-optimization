import GeneralDeltaIP.AstraRegular.Tree

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree

open Set BinaryMatroids TableauTests
open scoped Classical symmDiff



variable {α : Type} [Fintype α] {F G M : Matroid α} {k : ℕ}

open private unsplit_one unsplit_two rank_le_card from GroupOptimization.TU.TriangleUnsplitting

private theorem separation_swap {j : ℕ} {D : Set α} (h : IsSeparation j F D) :
    IsSeparation j F (F.E \ D) := by
  have he : F.E \ (F.E \ D) = D := sdiff_sdiff_cancel_left h.1
  refine ⟨sdiff_subset, h.2.2.1, he.symm ▸ h.2.1, ?_⟩
  rw [(connectivityLaws F D h.1).1]
  exact h.2.2.2

private theorem exact_swap {j : ℕ} {D : Set α} (h : IsExactSeparation j F D) :
    IsExactSeparation j F (F.E \ D) :=
  ⟨separation_swap h.1, (connectivityLaws F D h.1.1).1.symm ▸ h.2⟩

omit [Fintype α] in
private theorem opposite_shore {D : Set α} (hD : D ⊆ F.E) {S : Set α}
    (hS : S ⊆ D ∨ S ⊆ F.E \ D) :
    D ⊆ F.E \ S ∨ F.E \ D ⊆ F.E \ S := by
  rcases hS with h | h
  · exact Or.inr (by tauto_set)
  · exact Or.inl (by tauto_set)

set_option maxHeartbeats 1000000 in
private theorem lift_shore (h : Splice k F G M) {D : Set α}
    (hD : D ⊆ F.E \ (F.E ∩ G.E)) :
    D ⊆ M.E ∧ G.E \ F.E ⊆ M.E \ D ∧ rank M D = rank F D ∧
      rank F (F.E \ D) ≤ rank M (M.E \ D) ∧ connectivity M D = connectivity F D := by
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  have he : M.E = X ∪ Y := by rw [h.2.2.2.2.1, symmDiff_def]; dsimp [X, Y, S]; tauto_set
  have hf : F.E \ D = (X \ D) ∪ S := by dsimp [X, S] at *; tauto_set
  have hm : M.E \ D = (X \ D) ∪ Y := by rw [he]; dsimp [X, Y, S] at *; tauto_set
  obtain ⟨hfS, _, _, hcut⟩ := (sum_side h).1
  obtain ⟨hgS, _, _, _⟩ := (sum_side (swap_sum h)).1
  obtain ⟨hr, hn, hl⟩ := hcut D hD
  have hg : rank G (G.E ∩ F.E) ≤ rank G G.E := rank_mono _ inter_subset_left
  change rank F S + 1 = k at hfS
  change rank G (G.E ∩ F.E) + 1 = k at hgS
  rw [inter_comm G.E F.E] at hg hgS
  change rank M ((X \ D) ∪ Y) + rank F S =
    rank F ((X \ D) ∪ S) + rank G G.E at hn
  refine ⟨hD.trans (he.symm ▸ subset_union_left), ?_, hr, ?_, hl⟩
  · rw [hm]
    have hy : G.E \ F.E = Y := by dsimp [Y, S]; tauto_set
    rw [hy]
    exact subset_union_right
  · rw [hm, hf]
    omega

omit [Fintype α] in
private theorem singleton_marks {S : Set α} (hS : S ⊆ F.E)
    (ht : S.ncard = 1 ∨ S.ncard = 3 ∧ F.IsCircuit S) :
    TriangleSums.IsVirtualSeparatorFamily F {S} := by
  refine ⟨by simp, ?_⟩
  intro T hT
  obtain rfl := mem_singleton_iff.mp hT
  exact ⟨hS, ht⟩

omit [Fintype α] in
private theorem port_three {S : Set α} (h : Port F S 3) : S.ncard = 3 ∧ F.IsCircuit S := by
  rcases h.2.2 with ⟨h,_⟩|⟨h,_⟩|⟨_,n,c⟩ <;> first | exact ⟨n,c⟩ | contradiction

private theorem connected_side (h : Splice k F G M) (hk : k = 2 ∨ k = 3)
    (hc : KConnected 2 M) : KConnected 2 F := by
  intro j hj D hsep
  have hj1 : j = 1 := by have := hsep.2.2.2; omega
  subst j
  let S := F.E ∩ G.E
  have hun : S ⊆ D ∨ S ⊆ F.E \ D := by
    rcases hk with rfl | rfl
    · obtain ⟨e,he⟩ := ncard_eq_one.mp (show S.ncard = 1 by
        rcases h.2.2.1.2.2 with ⟨h,_⟩|⟨_,n,_⟩|⟨h,_⟩ <;> first | exact n | contradiction)
      change S = {e} at he
      rw [he]
      have hg : e ∈ F.E := inter_subset_left (he.symm ▸ mem_singleton e)
      by_cases hd : e ∈ D
      · exact Or.inl (singleton_subset_iff.mpr hd)
      · exact Or.inr (singleton_subset_iff.mpr ⟨hg, hd⟩)
    · obtain ⟨hS,ht⟩ := port_three h.2.2.1
      exact (unsplit_one (singleton_marks inter_subset_left (Or.inr ⟨hS, ht⟩)) hsep).2
        _ (mem_singleton S) hS
  have hany (A : Set α) (hA : IsSeparation 1 F A) (hs : A ⊆ F.E \ S) : False := by
    obtain ⟨hsM, hy, _, _, hconnVal⟩ := lift_shore h hs
    have hr := (sum_side (swap_sum h)).1.2.1
    have ord := (sum_side (swap_sum h)).1.1
    have mono := rank_mono G (inter_subset_left (s := G.E) (t := F.E))
    have low := rank_le_card G (G.E \ (G.E ∩ F.E))
    have eq : G.E \ (G.E ∩ F.E) = G.E \ F.E := by tauto_set
    rw [eq] at low hr
    have hn := ncard_le_ncard hy
    exact hc 1 (by decide) A ⟨hsM, hA.2.1, by omega, hconnVal.symm ▸ hA.2.2.2⟩
  rcases opposite_shore hsep.1 hun with hd | hd
  · exact hany D hsep hd
  · exact hany _ (separation_swap hsep) hd

private theorem reduced_side (h : Splice 3 F G M) (hr : Reduced M) : Reduced F := by
  have hc := connected_side h (Or.inr rfl) hr.1
  refine ⟨hc, ?_⟩
  intro D hd hrD hrD'
  let S := F.E ∩ G.E
  obtain ⟨hS,ht⟩ := port_three h.2.2.1
  obtain ⟨A, hu, ha, hra, hra'⟩ :=
    unsplit_two (singleton_marks inter_subset_left (Or.inr ⟨hS, ht⟩)) hc hd hrD hrD'
  have hany (Z : Set α) (hZ : IsExactSeparation 2 F Z) (hs : Z ⊆ F.E \ S)
      (hl : 2 ≤ rank F Z) (hr' : 2 ≤ rank F (F.E \ Z)) : False := by
    obtain ⟨hsM, _, hEq, hrM, hconnVal⟩ := lift_shore h hs
    apply hr.2 Z _ (hEq.symm ▸ hl) (hr'.trans hrM)
    exact ⟨⟨hsM, hZ.1.2.1, hr'.trans (hrM.trans (rank_le_card M _)), hconnVal.symm ▸ hZ.1.2.2.2⟩,
      hconnVal.symm ▸ hZ.2⟩
  rcases opposite_shore hu.1 (hu.2 S (mem_singleton S) hS) with hA | hA
  · exact hany A ha hA hra hra'
  · exact hany _ (exact_swap ha) hA hra' (by rwa [sdiff_sdiff_cancel_left hu.1])


theorem ranks : Ranks := by
  intro α _ k F G M h
  exact ⟨(sum_side h).1,(sum_side (swap_sum h)).1,connected_side h,fun e ↦ by
    subst k
    exact reduced_side h⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree
