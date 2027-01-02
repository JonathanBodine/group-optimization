import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

private theorem commonIndependentBound_aux_piece {d h : ℕ} (C : Matrix (Fin d) (Fin h) ℚ)
    (O I J : Finset (Fin h)) (hi : contractedRank C O I = I.card) :
    (I ∩ J).card ≤ contractedRank C O J := by
  have cover : spanOf C (I ∪ O) ≤ spanOf C (J ∪ O) ⊔ spanOf C (I \ J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_cases h : j ∈ J ∪ O
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,h,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,by grind,rfl⟩)
  have cost : rankOf C (I \ J) ≤ (I \ J).card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (spanOf C (J ∪ O)) (spanOf C (I \ J))
  have bound := Submodule.finrank_mono cover
  have card := Finset.card_inter_add_card_sdiff I J
  unfold contractedRank rankOf at hi ⊢
  unfold rankOf at cost
  omega

/-- Equation (F.3) (Common independent sets). Contract the disjoint independent
sets O_X and O_Y separately. For every split of the remaining columns, the two
ranks bound the two parts of any common independent set. -/
theorem commonIndependentBound {d h : ℕ} (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ)
    (O_X O_Y : Finset (Fin h)) (distinct : Function.Injective C.col)
    (disjoint : Disjoint O_X O_Y) (sizeX : O_X.card = k + 1) (sizeY : O_Y.card = k + 1)
    (indepX : LinearIndepOn ℚ C.col (O_X : Set (Fin h)))
    (indepY : LinearIndepOn ℚ C.col (O_Y : Set (Fin h))) :
    let C₀ := (O_X ∪ O_Y)ᶜ
    let r₁ := contractedRank C O_X
    let r₂ := contractedRank C O_Y
    ∀ I ⊆ C₀, r₁ I = I.card → r₂ I = I.card → ∀ J ⊆ C₀,
      I.card = (I ∩ J).card + (I \ J).card ∧
      (I ∩ J).card + (I \ J).card ≤ r₁ J + r₂ (C₀ \ J) := by
  intro C₀ r₁ r₂ I hI hx hy J _
  have eq : I ∩ (C₀ \ J) = I \ J := by grind
  have h := commonIndependentBound_aux_piece C O_Y I (C₀ \ J) hy
  rw [eq] at h
  exact ⟨(Finset.card_inter_add_card_sdiff I J).symm,
    Nat.add_le_add (commonIndependentBound_aux_piece C O_X I J hx) h⟩

end GroupOptimization.DeltaModularIP
end
