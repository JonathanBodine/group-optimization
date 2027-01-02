import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ProjectionRanksHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.SplitsAndComponents

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-- Appendix D.7 (F3), Projection ranks. Connectivity is the rank excess
and the dimension of the common span. Rank additivity characterizes a split
of a projection, and connectivity adds across a direct sum. -/
theorem projectionRanks {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    conn V Y + finrank (ZMod 2) V = rankOn V Y + rankOn V Yᶜ ∧
    conn V Y = finrank (ZMod 2) ↥(forms V Y ⊓ forms V Yᶜ) ∧
    (∀ Y₁ Y₂ : Set E, Disjoint Y₁ Y₂ →
      (Splits (proj V (Y₁ ∪ Y₂)) (Subtype.val ⁻¹' Y₁) ↔
        rankOn V Y₁ + rankOn V Y₂ = rankOn V (Y₁ ∪ Y₂))) ∧
    ∀ D, Splits V D → conn V Y =
      conn (sect V D) (Subtype.val ⁻¹' Y) + conn (sect V Dᶜ) (Subtype.val ⁻¹' Y) := by
  have ha := projectionRanks_aux_add V Y
  refine ⟨ha, ?_, ?_, ?_⟩
  · have hu : rankOn V Set.univ = finrank (ZMod 2) V := by
      exact Shared.Binary.finrank_copies_equiv (Equiv.Set.univ E) V
    have h := Submodule.finrank_sup_add_finrank_inf_eq (forms V Y) (forms V Yᶜ)
    have hsup : forms V Y ⊔ forms V Yᶜ = forms V Set.univ := by
      rw [forms, forms, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self]
      rfl
    rw [hsup, projectionRanks_aux_forms, hu, projectionRanks_aux_forms,
      projectionRanks_aux_forms] at h
    exact Nat.add_right_cancel (ha.trans ((add_comm _ _).trans h).symm)
  · intro S T hd
    have h := projectionRanks_aux_cut V (S ∪ T) S
    rw [show (S ∪ T) ∩ S = S by grind, show (S ∪ T) ∩ Sᶜ = T by
      have := Set.disjoint_left.mp hd
      grind] at h
    unfold Splits
    omega
  · intro D hd
    have hd' : Splits V Dᶜ := by
      rw [Splits, conn_eq, Shared.Binary.cutOrder_compl, ← conn_eq]
      exact hd
    have eq (S : Set E) (h : Splits V S) : sect V S = proj V S :=
      (Shared.Binary.cutOrder_eq_zero_iff V S).mp ((conn_eq V S).symm.trans h)
    rw [eq D hd, eq Dᶜ hd']
    have hdv := projectionRanks_aux_add V D
    have h₁ := projectionRanks_aux_cut V D Y
    have h₂ := projectionRanks_aux_cut V Dᶜ Y
    have h₃ := projectionRanks_aux_cut V Y D
    have h₄ := projectionRanks_aux_cut V Yᶜ D
    have split (S : Set E) := ((splitsAndComponents V).1 D hd).2 S |>.1
    rw [split Y, Set.inter_comm Y D, Set.inter_comm Y Dᶜ] at h₃
    rw [split Yᶜ, Set.inter_comm Yᶜ D, Set.inter_comm Yᶜ Dᶜ] at h₄
    rw [hd] at hdv
    omega

end GroupOptimization.DeltaModularIP
end
