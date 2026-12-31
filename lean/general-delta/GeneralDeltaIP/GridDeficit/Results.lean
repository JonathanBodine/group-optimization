import GeneralDeltaChallenges.GridLinks
import GeneralDeltaIP.TangleClosure.Cut

/-! # Balancing a deficient terminal cut

Move enough terminals onto the smaller shore to equalize the counts.
Subadditivity bounds the increase in cut order by the number moved,
so the strict deficit persists.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary
open scoped Classical

theorem deficit : Deficit := by
  intro K E _ _ U T s size fail
  unfold FullyLinked at fail
  push Not at fail
  obtain ⟨X,low⟩ := fail
  rw [Nat.card_coe_set_eq] at size
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard T X
  obtain ⟨A,small,gap⟩ : ∃ A : Set E, (T ∩ A).ncard ≤ s ∧ cutOrder U A < (T ∩ A).ncard := by
    by_cases left : (T ∩ X).ncard ≤ s
    · exact ⟨X,left,lt_min_iff.mp low |>.1⟩
    refine ⟨Xᶜ,?_,?_⟩
    · change (T \ X).ncard ≤ s
      omega
    rw [cutOrder_compl]
    exact (lt_min_iff.mp low).2
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T A
  obtain ⟨D,sub,moved⟩ := Set.exists_subset_card_eq
    (show s - (T ∩ A).ncard ≤ (T \ A).ncard by omega)
  have dis : Disjoint (T ∩ A) D := Set.disjoint_left.mpr fun _ h hd ↦ (sub hd).2 h.2
  have equal : (T ∩ (A ∪ D)).ncard = s := by
    rw [Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_right (sub.trans Set.sdiff_subset),
      Set.ncard_union_eq dis,moved]
    omega
  refine ⟨A ∪ D,by rwa [Nat.card_coe_set_eq],?_,?_⟩
  · rw [Nat.card_coe_set_eq]
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard T (A ∪ D)
    omega
  have bound := cutOrder_le_card U D
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  exact (cutOrder_union_le U A D).trans_lt (by omega)

end GroupOptimization.GeneralDeltaIP.Grid
