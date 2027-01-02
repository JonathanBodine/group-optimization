import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MovingLabelsIntoSubgroup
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

/-- Section K.9, Theorem 13.4(i), (b) (Generation after deletion). Under the cost
bounds, the cycle labels still generate G after deleting at most F vertices. -/
theorem cycleLabelsAfterDeletion (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) : 𝓗 H γ (surviving H X) = ⊤ := by
  let D := surviving H X
  let H' := restrictEdges H D
  let γ' := γ ∘ (Subtype.val : D → E)
  let K := 𝓗 H' γ' Set.univ
  have hk : K = 𝓗 H γ D := by
    simpa only [wordLabelsAfterDeletion_aux_empty, Finset.union_empty] using
      (wordLabelsAfterDeletion_aux_delete H γ X ∅).2
  rw [← hk]
  by_contra hn
  have loop : Loopless H' := fun e ↦ h.member.1 e.val
  let U := ⋃ O ∈ orbits H' ∅, orbitEdges H' O
  let H'' := restrictEdges H' U
  obtain ⟨δ,hd⟩ := movingLabelsIntoSubgroup H' loop γ'
  have bound : ClassBound q (𝓢 H'' δ Set.univ) cStar := h.bounds.2.2.1 K hn (𝓢 H'' δ Set.univ) (Or.inl rfl)
  have low := bound H'' δ ⟨fun e ↦ loop e.val,wordLabelsAfterDeletion_aux_pack H' U
    (wordLabelsAfterDeletion_aux_pack H D h.member.2.1),rfl⟩
  obtain ⟨Y,hy,eq⟩ := wordLabelsAfterDeletion_aux_witness _ _ low
  apply wordLabelsAfterDeletion_aux_impossible h X hX Y hy
  obtain ⟨a,b⟩ := wordLabelsAfterDeletion_aux_delete H γ X Y
  rw [← a, ← b, ← (hd Y).1, ← (hd Y).2, AddSubgroup.coe_map, eq]

end
end GroupOptimization.DeltaModularIP.Words
end
