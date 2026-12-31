import GeneralDeltaChallenges.TableDemands
import GeneralDeltaIP.MarkLink.Step

/-! # Uncrossing cuts with extra demands on both sides

The two unions of labels coincide with the corresponding unions of
shores, but the new intersections can be smaller when labels play
several roles. Rank monotonicity gives the needed inequality.
-/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Relations Mark Module

variable {E : Type} [Fintype E] {U : Space E} {P S T D : Set E} {m : ℕ}

private theorem rank_bound (U : Space E) (A B X Y : Set E)
    (large : X ⊆ A ∪ B) (small : Y ⊆ A ∩ B) :
    rk U X + rk U Y ≤ rk U A + rk U B :=
  (Nat.add_le_add (Linking.mono U large) (Linking.mono U small)).trans
    (finrank_project_submodular U A B)

private theorem demand_bound (lower : Lower U P S T m) (L R : Set E) (sub : D ⊆ P) :
    finrank (ZMod 2) U + m ≤ cost U P (S ∪ L) (T ∪ R) D := by
  apply (lower D sub).trans
  exact Nat.add_le_add (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_left))
    (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_left))

theorem uncross : Uncross := by
  rintro E _ U P S T m lower L R L' R' D D' ⟨sub,eq⟩ ⟨sub',eq'⟩
  have un := Set.union_subset sub sub'
  have both : D ∩ D' ⊆ P := Set.inter_subset_left.trans sub
  have x := demand_bound lower (L ∪ L') (R ∩ R') un
  have y := demand_bound lower (L ∩ L') (R ∪ R') both
  have a := rank_bound U (S ∪ L ∪ D) (S ∪ L' ∪ D')
    (S ∪ (L ∪ L') ∪ (D ∪ D')) (S ∪ (L ∩ L') ∪ (D ∩ D'))
    (by grind) (by grind)
  have b := rank_bound U (T ∪ R ∪ (P \ D)) (T ∪ R' ∪ (P \ D'))
    (T ∪ (R ∪ R') ∪ (P \ (D ∩ D'))) (T ∪ (R ∩ R') ∪ (P \ (D ∪ D')))
    (by grind) (by grind)
  refine ⟨⟨un,?_⟩,⟨both,?_⟩⟩ <;> unfold cost at x y eq eq' ⊢ <;> omega

/-- A family containing the empty and singleton demands and closed under
unions contains every finite demand set. -/
private theorem grow (F : Set E → Prop) (join : ∀ A B, F A → F B → F (A ∪ B))
    (D : Set E) (small : ∀ J ⊆ D, J.ncard ≤ 1 → F J) : F D := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => exact small _ Set.Subset.rfl (by simp)
  | @insert i D _ _ ih =>
    have one := small {i} (Set.singleton_subset_iff.mpr (Set.mem_insert i D)) (by simp)
    have rest := ih (fun J sub ↦ small J (sub.trans (Set.subset_insert i D)))
    rw [Set.insert_eq]
    exact join _ _ one rest

theorem allDemands : AllDemands := by
  intro E _ U P S T A B m lower small
  refine grow (fun L ↦ Accept U P S T m L B) ?_ A ?_
  · rintro L L' ⟨D,h⟩ ⟨D',h'⟩
    exact ⟨D ∪ D',by simpa only [Set.inter_self] using
      (uncross U P S T m lower L B L' B D D' h h').1⟩
  intro L sub le
  refine grow (Accept U P S T m L) ?_ B (small L sub le)
  rintro R R' ⟨D,h⟩ ⟨D',h'⟩
  exact ⟨D ∩ D',by simpa only [Set.inter_self] using
    (uncross U P S T m lower L R L R' D D' h h').2⟩

end GroupOptimization.GeneralDeltaIP.TableCut
