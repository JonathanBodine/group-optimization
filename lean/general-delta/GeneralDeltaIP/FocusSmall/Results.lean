import GeneralDeltaChallenges.FocusCore
import GeneralDeltaIP.TangleClosure.Results

/-! # Small unions of blocks in a view -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Module Block
open scoped Classical

theorem smallUnion_of_order (ord : ViewOrder) : SmallUnion := by
  intro E M C _ _ _ U Z p q f view P tan small A few
  have low (B : Set C) (sub : B ⊆ A) : cutOrder U (p ⁻¹' B) ≤ 10 := by
    have incl : seen q B ⊆ seen q A := by
      rintro j ⟨c,hc,hj⟩
      exact ⟨c,sub hc,hj⟩
    have rank := (project Z (seen q B)).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at rank
    exact (ord _ _ _ _ _ view B).trans (rank.trans ((Set.ncard_le_ncard incl).trans few))
  suffices all : ∀ B ⊆ A, P (p ⁻¹' B) from all A Set.Subset.rfl
  intro B
  induction B, B.toFinite using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [Set.preimage_empty]
    exact tan.empty
  | @insert c B _ _ ih =>
    intro sub
    have parts := Set.insert_subset_iff.mp sub
    have order := low (insert c B) sub
    rw [Set.insert_eq,Set.preimage_union] at order ⊢
    exact tan.union (low {c} (Set.singleton_subset_iff.mpr parts.1)) (low B parts.2)
      (small c) (ih parts.2) order

theorem many_of_order (ord : ViewOrder) : Many := by
  intro E M C _ _ _ U Z p q f view P tan small
  by_contra! few
  have size : (seen q Set.univ).ncard ≤ 10 := by
    apply (Set.ncard_le_ncard (Set.subset_univ _)).trans
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  have all := smallUnion_of_order ord U Z p q f view P tan small Set.univ size
  rw [Set.preimage_univ] at all
  exact tan.not_univ all

end GroupOptimization.GeneralDeltaIP.Focus
