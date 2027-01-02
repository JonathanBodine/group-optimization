import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions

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

omit [Fintype V] [Fintype E] [Fintype G] in
lemma wordLabelsAfterDeletion_aux_word (H : SignedGraph V E) (γ : E → G)
    (D : Set E) (T : Set D) :
    𝓢 (restrictEdges H D) (γ ∘ Subtype.val) T = 𝓢 H γ (Subtype.val '' T) := by
  ext g
  apply or_congr_right
  constructor
  · rintro ⟨F, sub, ⟨ne,bal⟩, rfl⟩
    refine ⟨F.image Subtype.val, ?_, ⟨ne.image _, fun v ↦ ?_⟩, ?_⟩
    · intro e he
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      exact ⟨_,sub hd,rfl⟩
    · rw [Finset.sum_image Subtype.val_injective.injOn]
      exact bal v
    · rw [Finset.sum_image Subtype.val_injective.injOn]
      rfl
  · rintro ⟨F, sub, ⟨ne,bal⟩, rfl⟩
    let f : F → D := fun e ↦ (sub e.property).choose
    have hf (e : F) : f e ∈ T ∧ (f e).val = e.val := (sub e.property).choose_spec
    have hi : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      rw [← (hf x).2, ← (hf y).2, h]
    refine ⟨F.attach.image f, ?_, ⟨ne.attach.image _,fun v ↦ ?_⟩,?_⟩
    · intro e he
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
      exact (hf d).1
    · rw [Finset.sum_image hi.injOn]
      change ∑ x ∈ F.attach, H.incidence v (f x).val = 0
      simp_rw [fun x ↦ (hf x).2]
      rw [Finset.sum_attach, bal]
    · rw [Finset.sum_image hi.injOn]
      simp only [Function.comp_apply, fun x ↦ (hf x).2, Finset.sum_attach]

omit [Fintype V] [Fintype E] [Fintype G] in
lemma wordLabelsAfterDeletion_aux_cycles (H : SignedGraph V E) (γ : E → G)
    (D : Set E) (T : Set D) :
    𝓗 (restrictEdges H D) (γ ∘ Subtype.val) T = 𝓗 H γ (Subtype.val '' T) := by
  unfold 𝓗
  congr 1
  ext g
  constructor
  · rintro ⟨C,hC,rfl⟩
    let C' : DirectedCycle H :=
      ⟨C.length,C.positive,C.state,fun i ↦ (C.edge i).val,C.follows⟩
    refine ⟨C',?_,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hC (Set.mem_range_self i),rfl⟩
  · rintro ⟨C,hC,rfl⟩
    choose e he hv using fun i ↦ hC (Set.mem_range_self i)
    have a (i) : (restrictEdges H D).CoverArc (e i) (C.state i)
        (C.state (SignedGraph.next i)) := by
      change H.CoverArc (e i).val _ _
      rw [hv]
      exact C.follows i
    refine ⟨⟨C.length,C.positive,C.state,e,a⟩,Set.range_subset_iff.mpr he,?_⟩
    change (∑ i, γ (e i).val) = ∑ i, γ (C.edge i)
    simp_rw [hv]

end
end GroupOptimization.DeltaModularIP.Words
end
