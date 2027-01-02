import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.TimesAlongLinkageHelpers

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

/-- (T3) (Strict time jumps). Under the assumptions of Lemma K.5 with least residual
weights θ, a strict jump saturates the split arc and the state lies on the linkage. -/
theorem strictTimeJumps (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    ∀ x ∈ D.Ψ.states, tMinus θ x < tPlus θ x →
      averageFlow D.P (.split x) = 1 ∧ ∃ i, x ∈ (D.P i).states := by
  intro x hx jump
  have sat : 1 ≤ averageFlow D.P (.split x) := by
    by_contra! lt
    have r : Residual D (.minus x) (.plus x) 0 :=
      ⟨.split x,hx,Or.inl ⟨lt,rfl,rfl,rfl⟩⟩
    exact jump.not_ge (by simpa only [add_zero,tMinus,tPlus] using timesAlongLinkage_aux_bar D θ hθ r)
  have le (z : State V) : ({j | z ∈ (D.P j).states}.ncard : ℝ) ≤ 1 := by
    have b : {j | z ∈ (D.P j).states}.ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr fun i hi j hj ↦ Classical.byContradiction
        fun ne ↦ Set.disjoint_left.mp (D.lightest.1.2 ne) hi hj
    exact_mod_cast b
  have a := le x
  have b := le (mate x)
  simp only [averageFlow,Arc.φ,Arc.On] at sat ⊢
  refine ⟨by linarith,?_⟩
  by_contra! hn
  have e : {i | x ∈ (D.P i).states} = ∅ := Set.eq_empty_of_forall_notMem hn
  rw [e,Set.ncard_empty,Nat.cast_zero] at sat
  linarith

end
end GroupOptimization.DeltaModularIP.Words
end
