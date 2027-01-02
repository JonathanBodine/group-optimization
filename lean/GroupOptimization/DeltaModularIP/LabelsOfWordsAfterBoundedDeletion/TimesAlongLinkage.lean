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

/-- (T1) (Monotonicity along the linkage). In the proof of Lemma K.5 with least
residual weights θ, θ̄ increases by at least the weight of each arc from source to
sink along a linkage path. In particular t⁻ ≤ t⁺ on those paths. -/
theorem timesAlongLinkage (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    (∀ i, ∀ e : Arc V E, e.On (D.P i) → θbar θ e.tail + e.cost D.R ≤ θbar θ e.head) ∧
      ∀ i, ∀ x ∈ (D.P i).states, tMinus θ x ≤ tPlus θ x := by
  have along (i) (e : Arc V E) (he : e.On (D.P i)) :
      θbar θ e.tail + e.cost D.R ≤ θbar θ e.head := by
    have pos : 0 < averageFlow D.P e := by
      have le := timesAlongLinkage_aux_used D e i he
      have nn := Nat.cast_nonneg (α := ℝ) {j | e.φ.On (D.P j)}.ncard
      dsimp only [averageFlow]
      linarith
    have valid : e.Valid D.Ψ D.S := by
      cases e with
      | split x => exact (D.P i).inside.1 he
      | step a x y => exact timesAlongLinkage_aux_valid he
      | enter x =>
        obtain rfl : x = (D.P i).first := he
        exact (D.lightest.1.1 i).1
      | exit x =>
        obtain rfl : x = (D.P i).last := he
        exact (D.lightest.1.1 i).2
    have h : Residual D e.head e.tail (-e.cost D.R) := ⟨e,valid,Or.inr ⟨pos,rfl,rfl,rfl⟩⟩
    linarith only [timesAlongLinkage_aux_bar D θ hθ h]
  refine ⟨along,fun i x hx ↦ ?_⟩
  simpa only [Arc.cost, Arc.head, Arc.tail, add_zero,tMinus,tPlus] using along i (.split x) hx

end
end GroupOptimization.DeltaModularIP.Words
end
