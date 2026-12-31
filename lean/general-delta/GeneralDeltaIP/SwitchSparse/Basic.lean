import GeneralDeltaChallenges.SwitchTemplates

/-! # Correct the exceptional columns and subtract template rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

private def spread (S B : Set V) : Bits (↥B) →ₗ[ZMod 2] Bits (↥S) where
  toFun x v := if h : v.val ∈ B then x ⟨_,h⟩ else 0
  map_add' x y := by ext v; by_cases h : v.val ∈ B <;> simp [h]
  map_smul' c x := by ext v; by_cases h : v.val ∈ B <;> simp [h]

theorem repair_of_templates (give : Templates) : Repair := by
  intro I V _ _ A D S X Y best
  let R := restrictions A S '' D
  let U := Submodule.span (ZMod 2) R
  let B := X ∪ Y
  let f := spread S B
  have dim : finrank (ZMod 2) U ≤ D.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite R)).trans Set.ncard_image_le
  have size : finrank (ZMod 2) (LinearMap.range f) ≤ X.ncard + Y.ncard := by
    apply (LinearMap.finrank_range_le f).trans
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Set.ncard_union_le _ _
  refine ⟨U ⊔ LinearMap.range f,?_,?_⟩
  · refine ((Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range f))).trans ?_
    refine (Nat.add_le_add dim size).trans ?_
    have := best.2.1
    have := best.2.2.1
    omega
  intro i
  obtain ⟨j,hj,few⟩ := give A D S X Y best i
  let x : Bits (↥B) := fun v ↦ A i v - A j v
  have inU : restrictions A S j ∈ U := Submodule.subset_span ⟨j,hj,rfl⟩
  refine ⟨restrictions A S j + f x,Submodule.mem_sup.mpr
    ⟨_,inU,_,⟨x,rfl⟩,rfl⟩,?_⟩
  rw [wt,← Set.ncard_image_of_injective (f := (Subtype.val : S → V)) _ Subtype.val_injective]
  apply le_trans _ few
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨v,hv,rfl⟩
  change A i v - (A j v + f x v) ≠ 0 at hv
  by_cases mem : v.val ∈ B
  · simp [f,spread,x,mem] at hv
  refine ⟨⟨v.property,mem⟩,?_⟩
  simpa [f,spread,mem,sub_eq_zero] using hv

end GroupOptimization.GeneralDeltaIP.Switch
