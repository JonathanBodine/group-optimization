import GeneralDeltaChallenges.PartialDeviceFringe
import GeneralDeltaIP.Trace.Basic
import GeneralDeltaIP.Replication.Read

/-! # Cut order and controlled sizes on a retained set of labels -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Module Relations Replication
open scoped Classical

private theorem order_sum {E : Type} [Fintype E] (U : Space E) (A : Set E) :
    cutOrder U A + A.ncard =
      finrank (ZMod 2) (project U A) + finrank (ZMod 2) (project (dual U) A) := by
  have primal := cutOrder_add_finrank U A
  have other := finrank_project_dual_add_finrank U A
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at other
  omega

theorem keepsOrder : KeepsOrder := by
  intro E F _ _ U Z i S inj keep A sub
  let j : A → S := fun x ↦ ⟨x.val,sub x.property⟩
  have rank (V : Space E) (Y : Space F)
      (eq : copies V (Subtype.val : S → E) = copies Y (i ∘ Subtype.val)) :
      finrank (ZMod 2) (project V A) = finrank (ZMod 2) (project Y (i '' A)) := by
    have image : i '' A = Set.range ((i ∘ (Subtype.val : S → E)) ∘ j) := by
      ext x
      exact ⟨fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,h⟩,fun ⟨a,h⟩ ↦ ⟨a.val,a.property,h⟩⟩
    rw [image,Trace.finrank_project_range,← copies_comp,← eq,copies_comp]
    rfl
  apply Nat.add_right_cancel (m := A.ncard)
  rw [order_sum,rank _ _ keep.1,rank _ _ keep.2,← order_sum,Set.ncard_image_of_injective _ inj]

theorem size : Size := by
  intro E F _ _ U V W Z i S g h k inj keep pol near mono control A sub cut big
  have bound : cutOrder V (i '' A) ≤ k + 2*h := by
    have same : cutOrder V (i '' A) = cutOrder W (i '' A) := by
      rcases pol with rfl | rfl
      · rfl
      exact (cutOrder_dual V _).symm
    rw [same]
    exact (cutOrder_le_add_two_mul_distance W Z _).trans
      (Nat.add_le_add ((keepsOrder U Z i S inj keep A sub).symm.trans_le cut)
        (Nat.mul_le_mul_left _ near))
  have limit := (control (i '' A)).trans (mono bound)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ inj] at limit
  have off : i '' Aᶜ ⊆ (i '' A)ᶜ := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,same⟩
    exact ha (inj same ▸ hb)
  have lower := Set.ncard_le_ncard off
  rw [Set.ncard_image_of_injective _ inj] at lower
  exact (min_le_iff.mp limit).resolve_right (big.trans_le lower).not_ge

end GroupOptimization.GeneralDeltaIP.PartialDevice
