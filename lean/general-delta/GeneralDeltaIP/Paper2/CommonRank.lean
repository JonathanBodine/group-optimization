import GeneralDeltaIP.Paper2.CommonReduction

/-! # Both modular codimensions and the prime-power divisor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)} [Fintype ι]
variable {p : ℕ} [Fact p.Prime]

theorem rank_sum : finrank (ZMod p) ↥(modP p L ⊔ modP p R) + rank L R p =
    finrank (ZMod p) (modP p (L ⊔ R)) := by
  let f := reduction L R p
  let V := modP p (L ⊔ R)
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  rw [← image_ker,← (Submodule.equivMapOfInjective V.subtype V.subtype_injective
    (LinearMap.ker f)).finrank_eq,add_comm]
  exact h

theorem codimensions : Codimensions := by
  intro ι _ L R p _
  refine ⟨?_,?_,?_,rank_sum⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,(mem_integralPoints.mp hz).1,rfl⟩,⟨z,(mem_integralPoints.mp hz).2,rfl⟩⟩
  · rw [← image_ker]
    exact fun _ h ↦ by obtain ⟨z,_,rfl⟩ := h; exact z.property
  · have q := Submodule.finrank_sup_add_finrank_inf_eq L R
    have t := Submodule.finrank_sup_add_finrank_inf_eq (modP p L) (modP p R)
    have s := rank_sum (p := p) (L := L) (R := R)
    simp only [finrank_modP] at t s ⊢
    omega

theorem divisor : p ^ rank L R p ∣ index L R := by
  have fg : Finite (G L R) := (magnitudes L R).1
  let P := LinearMap.range (LinearMap.lsmul ℤ (G L R) p)
  have e : Nat.card (ModN (G L R) p) = p ^ rank L R p := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
    rfl
  rw [← e]
  have h := P.toAddSubgroup.index_dvd_card
  rw [AddSubgroup.index_eq_card] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
