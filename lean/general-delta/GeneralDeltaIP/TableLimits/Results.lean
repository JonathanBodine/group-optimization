import GeneralDeltaChallenges.TableCut
import GeneralDeltaIP.GridMaximum.Results

/-! # Bounding the cost of every partition of the common columns -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Module Binary Relations Mark

private theorem missing {E : Type} [Fintype E] {U : Space E} {S H : Set E}
    (full : Spans U (S ∪ H)) (D A : Set E) (cover : H ⊆ D ∪ A) :
    finrank (ZMod 2) U ≤ rk U (S ∪ D) + A.ncard := by
  obtain ⟨J,sub,same,eq⟩ := Grid.Maximum.basis U (S ∪ D) A
  have bound := Linking.mono U (Set.union_subset_union_right S cover)
  rw [← Set.union_assoc,← same,eq,show rk U (S ∪ H) = _ from full] at bound
  exact bound.trans (Nat.add_le_add_left (Set.ncard_le_ncard sub) _)

theorem converse : Converse := by
  rintro E _ U P S T H m ⟨sub,ind,size,left,right⟩ D _
  have a := missing left D (H \ D) (fun i hi ↦ by
    by_cases h : i ∈ D
    · exact .inl h
    exact .inr ⟨hi,h⟩)
  have b := missing right (P \ D) (H ∩ D) (fun i hi ↦ by
    by_cases h : i ∈ D
    · exact .inr ⟨hi,h⟩
    exact .inl ⟨sub hi,h⟩)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard H D
  unfold cost
  omega

theorem exactOrder : ExactOrder := by
  intro E _ U P S T full _
  let F := {D : Set E | D ⊆ P}
  obtain ⟨D,sub,least⟩ := Set.exists_min_image F (cost U P S T) F.toFinite ⟨P,Set.Subset.rfl⟩
  have cover : P ∪ S ⊆ (S ∪ D) ∪ (T ∪ (P \ D)) := by
    rintro i (hi|hi)
    · by_cases h : i ∈ D
      · exact .inl (.inr h)
      exact .inr (.inr ⟨hi,h⟩)
    exact .inl (.inl hi)
  have bound : finrank (ZMod 2) U ≤ cost U P S T D := by
    rw [← show rk U (P ∪ S) = _ from full]
    exact (Linking.mono U cover).trans ((Nat.le_add_right _ _).trans
      (finrank_project_submodular U (S ∪ D) (T ∪ (P \ D))))
  refine ⟨cost U P S T D - finrank (ZMod 2) U,?_,D,sub,?_⟩
  · intro A ha
    rw [Nat.add_sub_of_le bound]
    exact least A ha
  exact (Nat.add_sub_of_le bound).symm

end GroupOptimization.GeneralDeltaIP.TableCut
