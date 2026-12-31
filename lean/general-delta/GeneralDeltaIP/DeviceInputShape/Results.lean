import GeneralDeltaChallenges.DeviceInputs
import GeneralDeltaIP.DeviceClip.Results

/-! # The nonzero forms carried by two input bits -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Function Relations Module Binary
open scoped Classical

variable {I M C : Type} [Fintype I]

/-- Restriction to the masked input space is faithful on local forms. -/
private theorem count_forms {D : Set I} (two : D.ncard ≤ 2) :
    {a : Form I | ∀ z, a (D.indicator z) = a z}.ncard ≤ 4 := by
  let V := (⊤ : Space I).map (keep D)
  have rank : finrank (ZMod 2) V ≤ 2 := by
    rw [show V = (⊤ : Space I).map (keep D) from rfl,finrank_keep]
    have h := (project (⊤ : Space I) D).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    exact h.trans two
  let L := {a : Form I | ∀ z, a (D.indicator z) = a z}
  let r : L → (V →ₗ[ZMod 2] ZMod 2) := fun a ↦ a.val.comp V.subtype
  have inj : Injective r := by
    intro a b eq
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact (a.property z).symm.trans ((DFunLike.congr_fun eq
      ⟨_,z,Submodule.mem_top,rfl⟩).trans (b.property z))
  let _ := Fintype.ofInjective (fun f : V →ₗ[ZMod 2] ZMod 2 ↦ (f : V → ZMod 2))
    DFunLike.coe_injective
  have bound := Nat.card_le_card_of_injective r inj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),
    Module.finrank_linearMap,Module.finrank_self,mul_one,ZMod.card] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) rank)

theorem inputShape : InputShape := by
  intro I M C _ _ _ u s g two nz sep loc i
  let _ := Fintype.ofInjective (fun a : Form I ↦ (a : Bits I → ZMod 2)) DFunLike.coe_injective
  let S := s ⁻¹' {i}
  let D := u ⁻¹' {i}
  let L := {a : Form I | ∀ z, a (D.indicator z) = a z}
  have inj : Set.InjOn g S := fun j hj k hk eq ↦
    sep j k ((show s j = i from hj).trans (show s k = i from hk).symm) eq
  have live : 0 ∉ g '' S := by
    rintro ⟨j,_,eq⟩
    exact nz j eq
  have local_g (j) (hj : j ∈ S) : g j ∈ L := by
    intro z
    have h := loc j z
    rw [show s j = i from hj] at h
    exact h
  have sub : insert 0 (g '' S) ⊆ L := by
    rintro _ (rfl | ⟨j,hj,rfl⟩)
    · exact fun _ ↦ rfl
    exact local_g j hj
  have card : (insert 0 (g '' S)).ncard = S.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem live,inj.ncard_image]
  have upper : L.ncard ≤ 4 := count_forms (two i)
  have le := Set.ncard_le_ncard sub
  by_cases small : S.ncard ≤ 1
  · exact .inl (.inl (Set.ncard_le_one_iff_subsingleton.mp small))
  by_cases pair : S.ncard = 2
  · exact .inr pair
  have size : S.ncard = 3 := by omega
  have all := Set.eq_of_subset_of_ncard_le sub (by omega)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  let a := Subtype.val ∘ e
  have ran : Set.range a = S := by
    rw [show a = Subtype.val ∘ e from rfl,Set.range_comp,e.surjective.range_eq]
    simp
  have mem (i) : a i ∈ S := (e i).property
  have diff : g (a 0) + g (a 1) ∈ L := by
    intro z
    rw [LinearMap.add_apply,LinearMap.add_apply,local_g _ (mem 0) z,local_g _ (mem 1) z]
  have sum : g (a 0) + g (a 1) = g (a 2) := by
    rcases all.symm.subset diff with zero | ⟨j,hj,eq⟩
    · have same : g (a 0) = g (a 1) := by
        apply LinearMap.ext
        intro z
        exact (by decide : ∀ b c : ZMod 2, b+c = 0 → b = c) _ _ (DFunLike.congr_fun zero z)
      exact absurd (e.injective (Subtype.ext (inj (mem 0) (mem 1) same))) (by decide)
    obtain ⟨k,rfl⟩ := ran.symm.subset hj
    fin_cases k
    · exact (nz (a 1) (add_left_cancel (eq.symm.trans (add_zero _).symm))).elim
    · exact (nz (a 0) (add_right_cancel (eq.symm.trans (zero_add _).symm))).elim
    exact eq.symm
  refine .inl (.inr ⟨a,Subtype.val_injective.comp e.injective,ran,?_⟩)
  rintro _ ⟨z,rfl⟩
  change g (a 0) z + g (a 1) z + g (a 2) z = 0
  rw [← LinearMap.add_apply,sum,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Device
