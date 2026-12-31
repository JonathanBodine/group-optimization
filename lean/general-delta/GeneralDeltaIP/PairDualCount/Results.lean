import GeneralDeltaChallenges.PairDualBase
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Binary.Metric

/-! # Counting the discrepancies of a space and its orthogonal complement -/

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Module Binary Relations Signal

theorem dualCount : DualCount := by
  intro n D U self dim
  have total : Fintype.card (Label n) = (n+1) * 2 := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have ker := finrank_add_finrank_dual (LinearMap.ker D)
  have sum := finrank_add_finrank_dual U
  have inter := finrank_dual_inf_dual U (LinearMap.ker D)
  rw [self] at ker inter
  have left := finrank_map_add_finrank_inf_ker (dual U) D
  have right := finrank_map_add_finrank_inf_ker U D
  rw [total] at ker sum inter
  have half : finrank (ZMod 2) (LinearMap.ker D) = n + 1 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Nat.mul_two]
    exact ker
  simp only [dim,half] at inter sum right
  have same : finrank (ZMod 2) ↥(dual U ⊓ LinearMap.ker D) =
      finrank (ZMod 2) ↥(U ⊓ LinearMap.ker D) := by
    rw [Nat.mul_two, add_assoc, add_comm _ (finrank _ ↥(U ⊓ LinearMap.ker D))] at inter
    exact Nat.add_right_cancel inter
  have dim' : finrank (ZMod 2) (dual U) = n+1 := by
    rw [Nat.mul_two] at sum
    exact Nat.add_left_cancel sum
  rw [same,dim'] at left
  have eq : finrank (ZMod 2) ((dual U).map D) = finrank (ZMod 2) (U.map D) :=
    Nat.add_right_cancel (left.trans right.symm)
  exact Nat.card_congr (LinearEquiv.ofFinrankEq _ _ eq).toEquiv

theorem defectsOf (sd : SelfDual) (dc : DualCount) : DualDefects := by
  intro n M f g inj add orth
  obtain ⟨D, eval, self⟩ := sd M
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let F : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := f
      map_add' := add
      map_smul' := by
        intro r x
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl | rfl <;> simp [zero] }
  let U := LinearMap.range F
  have dim : finrank (ZMod 2) U = n+1 := by
    rw [show U = LinearMap.range F from rfl, LinearMap.finrank_range_of_inj
      (show Function.Injective F from inj), finrank_pi, Fintype.card_fin]
  have sub : Set.range (delta M ∘ g) ⊆ (dual U).map D := by
    rintro _ ⟨y,rfl⟩
    refine ⟨g y, mem_dual.mpr ?_, eval (g y)⟩
    rintro _ ⟨x,rfl⟩
    exact orth x y
  have image : (U.map D : Set (Bits (Label n))) = Set.range (delta M ∘ f) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
      exact ⟨x, (eval (f x)).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x, ⟨x,rfl⟩, eval (f x)⟩
  have h := Set.ncard_le_ncard sub
  rw [← image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  exact h.trans_eq (dc D U self dim)

end GroupOptimization.GeneralDeltaIP.PairDual
