import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.StatesCrossingLevelHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.StrictTimeJumps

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

/-- Equation (K.2) (States crossing a level). Under the assumptions of Lemma K.5
with least residual weights θ, at most n states cross a real level for either
choice of the closed endpoint. -/
theorem statesCrossingLevel (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) (α : ℝ) :
    (Y D.Ψ θ α).ncard ≤ n ∧ (Y' D.Ψ θ α).ncard ≤ n := by
  have bound (Z : Set (State V)) (sub : Z ⊆ D.Ψ.states)
      (sep : ∀ x ∈ Z, ∀ y ∈ Z, tMinus θ x < tPlus θ y) : Z.ncard ≤ n := by
    have used (x : Z) := (strictTimeJumps D θ hθ x (sub x.property)
      (sep x x.property x x.property)).2
    choose f hf using used
    have inj : Function.Injective f := by
      intro x y e
      obtain ⟨l, hl⟩ := hf x
      have hy := hf y
      rw [← e] at hy
      obtain ⟨m, hm⟩ := hy
      rcases lt_trichotomy l m with h | h | h
      · have le := statesCrossingLevel_aux_order D θ hθ _ l m h
        rw [hl, hm] at le
        exact (not_lt_of_ge le (sep _ y.property _ x.property)).elim
      · exact Subtype.ext (hl.symm.trans ((congrArg _ h).trans hm))
      · have le := statesCrossingLevel_aux_order D θ hθ _ m l h
        rw [hl, hm] at le
        exact (not_lt_of_ge le (sep _ x.property _ y.property)).elim
    rw [← Set.fintypeCard_eq_ncard]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
  exact ⟨bound _ (fun _ h ↦ h.1) (fun _ x _ y ↦ x.2.1.trans_lt y.2.2),
    bound _ (fun _ h ↦ h.1) (fun _ x _ y ↦ x.2.1.trans_le y.2.2)⟩

end
end GroupOptimization.DeltaModularIP.Words
end
