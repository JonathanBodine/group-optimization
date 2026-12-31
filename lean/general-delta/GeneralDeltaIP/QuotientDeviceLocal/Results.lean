import GeneralDeltaChallenges.QuotientDevice
import GeneralDeltaIP.Binary.CutOrder

/-! # Two input bits suffice for a shore of cut order at most two -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Module Relations Replication
open scoped Classical

/-- A small space can be parameterized by two bits, ignoring unused inputs. -/
private theorem two_bits {I : Type} [Fintype I] (D : Space I)
    (le : finrank (ZMod 2) D ≤ 2) :
    ∃ a : Two →ₗ[ZMod 2] Bits I, LinearMap.range a = D := by
  let e := (Module.finBasis (ZMod 2) D).equivFun
  let f := Fin.castLE le
  have inj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin 2 ↦ i.val) h)
  let p := read (ZMod 2) f
  have onto : Function.Surjective p := by
    intro x
    exact ⟨Function.extend f x 0,funext fun i ↦ inj.extend_apply x 0 i⟩
  refine ⟨D.subtype.comp (e.symm.toLinearMap.comp p),?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (e.symm (p x)).property
  intro y hy
  obtain ⟨x,hx⟩ := onto (e ⟨y,hy⟩)
  exact ⟨x,congrArg Subtype.val ((congrArg e.symm hx).trans (e.symm_apply_apply _))⟩

theorem localTwo : Local := by
  intro E _ U S small
  let P := sectionSpace U S
  let Y := project U S
  have sub : P ≤ Y := sectionSpace_le_project U S
  obtain ⟨W,compl⟩ := Submodule.exists_isCompl P
  let D := W ⊓ Y
  have total : P ⊔ D = Y := by
    refine le_antisymm (sup_le sub inf_le_right) ?_
    intro x hx
    have mem : x ∈ P ⊔ W := compl.sup_eq_top.ge Submodule.mem_top
    obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
    exact Submodule.mem_sup.mpr ⟨p,hp,w,⟨hw,(Y.add_mem_iff_right (sub hp)).mp hx⟩,rfl⟩
  have zero : P ⊓ D = ⊥ := (compl.disjoint.mono_right inf_le_left).eq_bot
  have dim : finrank (ZMod 2) D ≤ 2 := by
    have rank := Submodule.finrank_sup_add_finrank_inf_eq P D
    rw [total,zero,finrank_bot,add_zero] at rank
    have order : cutOrder U S + finrank (ZMod 2) P = finrank (ZMod 2) Y :=
      cutOrder_add_finrank_sectionSpace U S
    omega
  obtain ⟨a,ha⟩ := two_bits D dim
  refine ⟨a,fun x ↦ ?_⟩
  change x ∈ Y ↔ ∃ b, x - a b ∈ P
  rw [← total,← ha,Submodule.mem_sup]
  constructor
  · rintro ⟨p,hp,_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,by simpa using hp⟩
  rintro ⟨b,hb⟩
  exact ⟨_,hb,_,⟨b,rfl⟩,sub_add_cancel _ _⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice
