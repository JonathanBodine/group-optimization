import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.CycleLabelsAfterDeletion
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.WordLabelsAfterDeletion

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

lemma LargeCost.proper (h : LargeCost H γ q 𝓢₀ cStar F) : 𝓢₀ ≠ Set.univ := by
  intro full
  have zero : cost H γ ≤ 0 := by
    apply Nat.sInf_le
    refine ⟨∅, rfl, ?_⟩
    rw [wordLabelsAfterDeletion h ∅ (Nat.zero_le _),
      cycleLabelsAfterDeletion h ∅ (Nat.zero_le _), full]
    rfl
  exact h.large.not_ge (zero.trans (Nat.zero_le _))

lemma LargeCost.order (h : LargeCost H γ q 𝓢₀ cStar F) : 2 ≤ Fintype.card G := by
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  by_contra! sub
  apply h.proper
  rw [← h.member.2.2]
  exact Set.eq_univ_of_forall fun y ↦ Or.inl (Subsingleton.elim y 0)

end
end GroupOptimization.DeltaModularIP.Words
end
