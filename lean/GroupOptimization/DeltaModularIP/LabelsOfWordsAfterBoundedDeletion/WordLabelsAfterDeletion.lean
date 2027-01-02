import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.WordLabelsAfterDeletionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared
open private Flow.MarkIntervals.divide Flow.MarkIntervals.charge from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

/-! ## K.9. Proof of Theorem 13.4(i) -/

variable {γ : E → G} {𝓢₀ : Set G} {cStar F : ℕ}

/-- Section K.9, Theorem 13.4(i), (a) (Persistence of word labels). Under the cost
bounds, deleting at most F vertices leaves 𝓢₀ unchanged. -/
theorem wordLabelsAfterDeletion (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) : 𝓢 H γ (surviving H X) = 𝓢₀ := by
  let D := surviving H X
  let S := 𝓢 H γ D
  have sub : S ⊆ 𝓢₀ := by
    rw [← h.member.2.2]
    rintro _ (rfl | ⟨W,_,hw,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨W,Set.subset_univ _,hw,rfl⟩
  by_contra hn
  have bound : ClassBound q S cStar := h.bounds.1 S (Set.ssubset_iff_subset_ne.mpr ⟨sub,hn⟩) (Or.inl rfl)
  let H' := restrictEdges H D
  let γ' := γ ∘ (Subtype.val : D → E)
  have hs : 𝓢 H' γ' Set.univ = S := by
    simpa only [wordLabelsAfterDeletion_aux_empty, Finset.union_empty] using
      (wordLabelsAfterDeletion_aux_delete H γ X ∅).1
  have low := bound H' γ' ⟨fun e ↦ h.member.1 e.val,
    wordLabelsAfterDeletion_aux_pack H D h.member.2.1,hs⟩
  obtain ⟨Y,hy,eq⟩ := wordLabelsAfterDeletion_aux_witness _ _ low
  obtain ⟨a,b⟩ := wordLabelsAfterDeletion_aux_delete H γ X Y
  apply wordLabelsAfterDeletion_aux_impossible h X hX Y hy
  rw [← a, ← b]
  exact eq

end
end GroupOptimization.DeltaModularIP.Words
end
