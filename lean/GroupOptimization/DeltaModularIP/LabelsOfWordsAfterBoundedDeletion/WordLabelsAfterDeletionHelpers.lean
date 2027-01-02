import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MovingLabelsIntoSubgroupHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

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

omit [Fintype V] [Fintype E] in
lemma wordLabelsAfterDeletion_aux_pack (H : SignedGraph V E)
    (D : Set E) (hp : H.PackingAtMost q) : (restrictEdges H D).PackingAtMost q := by
  rintro ⟨C,hc,hd⟩
  let f : D ↪ E := ⟨_,Subtype.val_injective⟩
  let C' : Fin (q+1) → H.Cycle := fun i ↦
    ⟨(C i).length,(C i).positive,(C i).vertex,(C i).edge.trans f,(C i).follows⟩
  exact hp ⟨C',hc,hd⟩

omit [Fintype V] [Fintype E] in
private lemma wordLabelsAfterDeletion_aux_survive (H : SignedGraph V E) (X Y : Finset V) :
    Subtype.val '' surviving (restrictEdges H (surviving H X)) Y = surviving H (X ∪ Y) := by
  ext e
  constructor
  · rintro ⟨d,h,rfl⟩
    have p := d.property
    simp only [surviving, Set.mem_ofPred_eq, restrictEdges, Finset.mem_union] at *
    change H.left d.val ∉ Y ∧ H.right d.val ∉ Y at h
    tauto
  · intro h
    simp only [surviving, Set.mem_ofPred_eq, Finset.mem_union, not_or] at h
    exact ⟨⟨e,h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩,rfl⟩

omit [Fintype V] [Fintype E] [Fintype G] in
lemma wordLabelsAfterDeletion_aux_delete (H : SignedGraph V E) (γ : E → G)
    (X Y : Finset V) :
    let H' := restrictEdges H (surviving H X)
    let γ' := γ ∘ (Subtype.val : surviving H X → E)
    𝓢 H' γ' (surviving H' Y) = 𝓢 H γ (surviving H (X ∪ Y)) ∧
    𝓗 H' γ' (surviving H' Y) = 𝓗 H γ (surviving H (X ∪ Y)) := by
  dsimp only
  rw [wordLabelsAfterDeletion_aux_word, wordLabelsAfterDeletion_aux_cycles,
    wordLabelsAfterDeletion_aux_survive]
  exact ⟨rfl,rfl⟩

omit [Fintype V] [Fintype E] in
lemma wordLabelsAfterDeletion_aux_empty (H : SignedGraph V E) :
    surviving H ∅ = Set.univ := by ext; simp [surviving]

omit [Fintype E] [Fintype G] in
lemma wordLabelsAfterDeletion_aux_witness (H : SignedGraph V E) (γ : E → G)
    {c : ℕ} (le : cost H γ ≤ c) :
    ∃ X : Finset V, X.card ≤ c ∧
      𝓢 H γ (surviving H X) = (𝓗 H γ (surviving H X) : Set G) := by
  let s := {m | ∃ X : Finset V, X.card = m ∧
    𝓢 H γ (surviving H X) = (𝓗 H γ (surviving H X) : Set G)}
  have hs : s.Nonempty := by
    refine ⟨_, Finset.univ, rfl, ?_⟩
    have no : surviving H Finset.univ = ∅ := by ext; simp [surviving]
    have z : {g | ∃ C : DirectedCycle H, Set.range C.edge ⊆ ∅ ∧ C.label γ = g} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨C,h,_⟩
      exact h (Set.mem_range_self (⟨0,C.positive⟩ : Fin C.length))
    rw [no, 𝓗, z, AddSubgroup.closure_empty]
    ext g
    simp only [AddSubgroup.mem_bot, SetLike.mem_coe, 𝓢, Set.mem_ofPred_eq]
    refine ⟨?_,Or.inl⟩
    rintro (h | ⟨F,hf,hw,_⟩)
    · exact h
    obtain ⟨e,he⟩ := hw.1
    exact (hf he).elim
  obtain ⟨X,hx,eq⟩ := Nat.sInf_mem hs
  exact ⟨X,hx.trans_le le,eq⟩

omit [Fintype E] in
lemma wordLabelsAfterDeletion_aux_impossible (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F)
    (Y : Finset V) (hY : Y.card ≤ cStar)
    (eq : 𝓢 H γ (surviving H (X ∪ Y)) = (𝓗 H γ (surviving H (X ∪ Y)) : Set G)) :
    False := by
  have le : cost H γ ≤ (X ∪ Y).card := Nat.sInf_le ⟨_,rfl,eq⟩
  have bound := Nat.mul_le_mul_right cStar (show 1 ≤ q + Fintype.card G by
    have := Fintype.card_pos (α := G)
    omega)
  have := h.large
  have := Finset.card_union_le X Y
  omega

end
end GroupOptimization.DeltaModularIP.Words
end
