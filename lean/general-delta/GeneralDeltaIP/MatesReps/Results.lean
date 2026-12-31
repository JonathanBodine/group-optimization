import GeneralDeltaChallenges.MatesDefect
import GeneralDeltaIP.SignalEndRules.Results

/-! # Representatives for each attainable boundary defect -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Function Signal Relations Border
open scoped Classical

theorem defectSize : DefectSize := by
  intro S T _ _ n P M
  have sub : Set.range (defect P M) ⊆ discrepancies P M ×ˢ (Set.univ : Set (Bits S)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,trivial⟩
  simpa only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard sub

theorem representatives : Representatives := by
  intro S T _ _ n d P M size
  have zero : defect P M 0 = 0 := by
    have add := (endRules P).1 0 0 0 0
    rw [zero_add, zero_add, CharTwo.add_self_eq_zero] at add
    exact Prod.ext (funext fun i ↦ by simp [defect,add])
      (funext fun i ↦ by simp [defect,evaluate])
  let D := Set.range (defect P M)
  have pick (y : D) : ∃ x, defect P M x = y.val ∧ (y.val = 0 → x = 0) := by
    by_cases h : y.val = 0
    · exact ⟨0,zero.trans h.symm,fun _ ↦ rfl⟩
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,hx,fun e ↦ (h e).elim⟩
  choose f read clear using pick
  obtain ⟨e⟩ : Nonempty (D ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact size
  have : Nonempty D := ⟨⟨_,0,rfl⟩⟩
  refine ⟨f ∘ invFun e,?_,?_⟩
  · intro x
    let y : D := ⟨_,x,rfl⟩
    refine ⟨e y,?_⟩
    rw [comp_apply, leftInverse_invFun e.injective y, read]
  intro t h
  exact clear _ ((read (invFun e t)).symm.trans h)

end GroupOptimization.GeneralDeltaIP.Mates
