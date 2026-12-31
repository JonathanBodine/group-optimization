import GeneralDeltaIP.GridBoth.Lift
import GeneralDeltaIP.Saturation.Extension

/-! # Critical labels force two tight terminal cuts

In a deficient deletion cut, either placement of the missing label
must restore full order. This requires a rank gain on each shore.
For a pin, apply the same argument in the dual and transfer the rank gains
back to the complementary shores.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Module
open scoped Classical

namespace BothCuts

variable {K E : Type} [Field K] [Fintype E] {T P Q : Set E} {e : E}
    {U : Submodule K (E → K)} {s : ℕ}

theorem restore (size : Nat.card T = 2*s) (linked : FullyLinked U T)
    (count : Nat.card ↥(T ∩ P) = s) (opp : Pᶜ = insert e Q)
    (low : finrank K (project U P) + finrank K (project U Q) < s + finrank K U) :
    cutOrder U P = s ∧ finrank K (project U (insert e Q)) = finrank K (project U Q) + 1 := by
  have bound := linked P
  rw [Nat.card_coe_set_eq] at size count
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at bound
  have balance := Set.ncard_inter_add_ncard_sdiff_eq_ncard T P
  have order := cutOrder_add_finrank U P
  rw [opp] at order
  have gain := Saturation.finrank_project_insert_le U Q e
  omega

theorem deletion (size : Nat.card T = 2*s) (linked : FullyLinked U T) (out : e ∉ T)
    (fail : ¬ FullyLinked (project U (survives e)) (residual T e)) :
    ∃ P Q, TwoSides U T s e P Q 1 := by
  obtain ⟨P,Q,sep,all,ps,qs,low⟩ := lift size out fail
  obtain ⟨po,qg⟩ := restore size linked ps (complement sep all) low
  rw [add_comm (finrank K (project U P))] at low
  obtain ⟨qo,pg⟩ := restore size linked qs (complement sep.symm ((Set.union_comm Q P).trans all)) low
  refine ⟨P,Q,sep,all,?_,?_,?_⟩
  · rintro _ (rfl|rfl) <;> assumption
  · rintro _ (rfl|rfl) <;> assumption
  rintro _ (rfl|rfl) <;> assumption

theorem opposite_gain (sep : Disjoint P Q) (all : P ∪ Q = survives e)
    (gain : finrank K (project (dual U) (insert e P)) = finrank K (project (dual U) P) + 1) :
    finrank K (project U (insert e Q)) = finrank K (project U Q) := by
  have out : e ∉ P := fun h ↦ (show e ∈ survives e from all ▸ (show e ∈ P ∪ Q from .inl h)) rfl
  have opp : (insert e P)ᶜ = Q := by
    rw [← complement sep.symm ((Set.union_comm Q P).trans all),compl_compl]
  have before := finrank_project_dual_add_finrank U P
  have after := finrank_project_dual_add_finrank U (insert e P)
  rw [complement sep all,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at before
  rw [opp,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_insert_of_notMem out] at after
  omega

theorem pinning (size : Nat.card T = 2*s) (linked : FullyLinked U T) (out : e ∉ T)
    (fail : ¬ FullyLinked (sectionSpace U (survives e)) (residual T e)) :
    ∃ P Q, TwoSides U T s e P Q 0 := by
  have link : FullyLinked (dual U) T := fun A ↦ by rw [cutOrder_dual]; exact linked A
  have bad : ¬ FullyLinked (project (dual U) (survives e)) (residual T e) := by
    rw [← dual_sectionSpace]
    exact fun h ↦ fail fun A ↦ by rw [← cutOrder_dual]; exact h A
  obtain ⟨P,Q,cut⟩ := deletion size link out bad
  refine ⟨P,Q,cut.sep,cut.union,cut.size,fun A hA ↦ ?_,?_⟩
  · rw [← cutOrder_dual]
    exact cut.order A hA
  rintro A (eq|eq)
  · rw [show A = P from eq]
    exact opposite_gain cut.sep.symm ((Set.union_comm Q P).trans cut.union)
      (cut.gain Q (.inr rfl))
  rw [show A = Q from eq]
  exact opposite_gain cut.sep cut.union (cut.gain P (.inl rfl))

end BothCuts

theorem bothCuts : BothCuts := by
  intro K E _ _ U T s e size linked out ess
  obtain ⟨P,Q,del⟩ := BothCuts.deletion size linked out ess.1
  obtain ⟨R,H,pin⟩ := BothCuts.pinning size linked out ess.2
  exact ⟨P,Q,R,H,del,pin⟩

end GroupOptimization.GeneralDeltaIP.Grid
