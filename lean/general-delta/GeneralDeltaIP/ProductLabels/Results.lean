import GeneralDeltaChallenges.ProductLabels

/-! # Evaluating the product label on an integral word -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N r : ℕ} {G : Type} [AddCommGroup G]

theorem augmentedLabel_eq (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (x : Fin N → ℤ) :
    label (augmentedLabel S W γ) x = augmentedTarget S (W *ᵥ x) (label γ x) := by
  apply Prod.ext
  · simp only [label, augmentedLabel, augmentedTarget, Prod.fst_sum, Prod.smul_fst]
  · funext j
    simp only [label, augmentedLabel, augmentedTarget, Prod.snd_sum, Prod.smul_snd,
      Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]

theorem residue_eq_iff (S : ℕ) (u t : Fin r → ℤ) :
    (fun j ↦ (u j : ZMod S)) = (fun j ↦ (t j : ZMod S)) ↔
      ∃ z : Fin r → ℤ, u = t + (S : ℤ) • z := by
  rw [eq_comm, funext_iff]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    funext j
    rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, ← hz j,
      add_sub_cancel]
  · rintro ⟨z, rfl⟩ j
    exact ⟨z j, by simp [zsmul_eq_mul]⟩

theorem augmentedLabel_iff (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (t : Fin r → ℤ) (α : G) (x : Fin N → ℤ) :
    label (augmentedLabel S W γ) x = augmentedTarget S t α ↔
      label γ x = α ∧ ∃ z : Fin r → ℤ, W *ᵥ x = t + (S : ℤ) • z := by
  rw [augmentedLabel_eq, augmentedTarget, augmentedTarget, Prod.mk.injEq, residue_eq_iff]

theorem product_card (G : Type) [Fintype G] (S r : ℕ) [NeZero S] :
    Fintype.card (G × (Fin r → ZMod S)) = Fintype.card G * S ^ r := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem productLabels : ProductLabels := ⟨@augmentedLabel_iff, product_card⟩

end GroupOptimization.GeneralDeltaIP.Gain
