import GeneralDeltaChallenges.MarkNetwork

/-! # Submodularity of the number of boundary vertices

Count all incident vertices once on each side. Exactly the boundary
vertices are counted twice. This expression also works with isolates.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

namespace GraphReduction

variable {ι V : Type} (G : Ends ι V) (S T : Set ι)

theorem touches_union : touches G (S ∪ T) = touches G S ∪ touches G T := by
  ext v
  constructor
  · rintro ⟨i,hi|hi,hv⟩
    · exact .inl ⟨i,hi,hv⟩
    exact .inr ⟨i,hi,hv⟩
  rintro (⟨i,hi,hv⟩|⟨i,hi,hv⟩)
  · exact ⟨i,.inl hi,hv⟩
  exact ⟨i,.inr hi,hv⟩

variable [Fintype V]

theorem touches_submodular :
    (touches G (S ∪ T)).ncard + (touches G (S ∩ T)).ncard ≤
      (touches G S).ncard + (touches G T).ncard := by
  have sub : touches G (S ∩ T) ⊆ touches G S ∩ touches G T := by
    rintro v ⟨i,hi,hv⟩
    exact ⟨⟨i,hi.1,hv⟩,⟨i,hi.2,hv⟩⟩
  rw [touches_union,← Set.ncard_union_add_ncard_inter (touches G S) (touches G T)]
  exact Nat.add_le_add_left (Set.ncard_le_ncard sub) _

theorem width_count : (touches G Set.univ).ncard + width G S =
    (touches G S).ncard + (touches G Sᶜ).ncard := by
  have h := Set.ncard_union_add_ncard_inter (touches G S) (touches G Sᶜ)
  rw [← touches_union,Set.union_compl_self] at h
  exact h

end GraphReduction

open GraphReduction

theorem boundaryLaws : BoundaryLaws := by
  intro ι V _ G S T
  have := touches_submodular G S T
  have opp := touches_submodular G Sᶜ Tᶜ
  rw [← Set.compl_inter,← Set.compl_union] at opp
  have := width_count G S
  have := width_count G T
  have := width_count G (S ∪ T)
  have := width_count G (S ∩ T)
  omega

end GroupOptimization.GeneralDeltaIP.Mark
