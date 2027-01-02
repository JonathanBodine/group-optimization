import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths

/-- Lemma I.4 (Characters). There are |G| complex characters and their sum
vanishes at every nonzero group element. -/
theorem characters (G : Type) [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂ) = Fintype.card G ∧
      ∀ ϱ : G, ϱ ≠ 0 → ∑ χ : AddChar G ℂ, χ ϱ = 0 := by
  let K : AddSubgroup G := ⊥
  obtain ⟨card, sums, _⟩ := GainGraphs.characterLaw K
  constructor
  · exact (Fintype.card_congr (Wall.characters G)).symm.trans (card.trans Wall.card_bottom)
  intro ϱ hϱ
  rw [← Equiv.sum_comp (Wall.characters G) (fun χ : AddChar G ℂ ↦ χ ϱ)]
  have ne : (ϱ : G ⧸ K) ≠ 0 := fun h ↦ hϱ ((QuotientAddGroup.eq_zero_iff ϱ).mp h)
  exact (sums ϱ).trans (ite_eq_right ne)

end GroupOptimization.DeltaModularIP.Cut
end
