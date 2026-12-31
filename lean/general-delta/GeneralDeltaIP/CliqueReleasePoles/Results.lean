import GeneralDeltaIP.CliqueReleasePoles.Basic

/-! # Releasing the exterior wires and spoke labels simultaneously -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Matrix Function
open scoped Classical

theorem releasePoles : ReleasePoles := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis layout r₁ roots
  choose J slot aux placed using
    placeCell X t f g R Y D I S F j₀ r₀ L₀ vis layout r₁ roots
  let P := {e | e ∈ J (t e)}
  let T := upper (sees X t f R) I j₀
  let q (z : Wire T r₁) := slot z.val.1 z.target
  let a (h : F) := aux (j₀ h)
  have sub (i) : J i ⊆ P := by
    intro e he
    change e ∈ J (t e)
    rwa [show t e = i from (placed i).inside he]
  refine ⟨P,q,a,Set.disjoint_left.mpr ?_,Placement.together vis.pieces.1
    (fun i ↦ (placed i).indep),?_⟩
  · rintro e ((he|⟨z,rfl⟩)|⟨h,rfl⟩) (hi : t _ ∈ I)
    · change e ∈ J (t e) at he
      rw [(placed (t e)).clear hi] at he
      exact he
    · have eq : t (q z) = z.val.1 :=
        ((placed z.val.1).link z.target z.property.1 z.property.2).1
      rw [eq] at hi
      have mem := z.property.1
      simp [upper,hi] at mem
    · have eq : t (a h) = j₀ h := ((placed (j₀ h)).spoke h rfl).1
      exact (layout.selected h).1 (eq ▸ hi)
  intro x p u tr zero
  have off (i) : ∀ e ∈ J i, x e = 0 := fun e he ↦ zero _ (sub i he)
  constructor
  · intro z
    obtain ⟨_,w,hw,small,one,fw,gw⟩ := (placed z.val.1).link z.target z.property.1 z.property.2
    exact (Placement.evaluate (off _) small one).trans ((tr w hw.1).trans
      (by rw [fw,gw,zero_dotProduct,add_zero,ScalarChoices.pair_dot]; rfl))
  intro h
  obtain ⟨_,w,hw,small,one,hubEq,single⟩ := (placed (j₀ h)).spoke h rfl
  exact (Placement.evaluate (off _) small one).trans ((tr w hw.1).trans
    (by rw [Placement.spoke_price vis hw.1 single,hubEq]))

end GroupOptimization.GeneralDeltaIP.Clique
