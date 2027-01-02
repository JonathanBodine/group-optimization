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

/-- (T2) (Times on reference arcs). Under the assumptions of Lemma K.5 with least
residual weights θ, each traversal arc xy of a reference has t⁻(y) ≤ t⁺(x). -/
theorem timesOnReferences (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    ∀ e x y, OnTraversal D.R e x y → tMinus θ y ≤ tPlus θ x := by
  intro e x y h
  have valid : D.Ψ.arc e x y := by
    obtain ⟨i,h | h⟩ := h
    · exact timesAlongLinkage_aux_valid h
    · exact (D.closed.2 _ _ _).mpr (timesAlongLinkage_aux_valid h)
  have le (a : Arc V E) : ({j | a.On (D.P j)}.ncard : ℝ) ≤ n := by
    have b := Set.ncard_le_card {j | a.On (D.P j)}
    rw [Nat.card_fin] at b
    exact_mod_cast b
  have low : averageFlow D.P (.step e x y) < (Arc.step e x y).capacity n := by
    simp only [averageFlow,Arc.capacity,Arc.φ]
    linarith [le (.step e x y),le (.step e (mate y) (mate x)),Nat.cast_nonneg (α := ℝ) n]
  have r : Residual D (.plus x) (.minus y) 0 :=
    ⟨.step e x y,valid,Or.inl ⟨low,rfl,rfl,by simp [Arc.cost,weight,h]⟩⟩
  simpa only [add_zero,tMinus,tPlus] using timesAlongLinkage_aux_bar D θ hθ r

end
end GroupOptimization.DeltaModularIP.Words
end
