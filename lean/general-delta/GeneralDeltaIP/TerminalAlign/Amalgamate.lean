import GeneralDeltaChallenges.TerminalGlue
import GeneralDeltaIP.TerminalPivot.Basic

/-! # Amalgamating two maps on a sum of subspaces

Choose a linear splitting of the addition map. The two readings agree
on the overlap, so the sum of the readings is independent of the splitting.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {W : Type}

private theorem glue_maps (P R : Submodule (ZMod 2) K) (f g : K →ₗ[ZMod 2] Bits W)
    (agree : ∀ x ∈ P, x ∈ R → f x = g x) :
    ∃ h : K →ₗ[ZMod 2] Bits W, ∀ x ∈ P, ∀ y ∈ R, h (x+y) = f x + g y := by
  let add := P.subtype.coprod R.subtype
  let read := (f.domRestrict P).coprod (g.domRestrict R)
  have kill (w) (zero : add w = 0) : read w = 0 := by
    obtain ⟨x,y⟩ := w
    change x.val + y.val = 0 at zero
    have eq := (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    change f x.val + g y.val = 0
    rw [agree _ x.property (eq.symm ▸ y.property),eq,twice]
  obtain ⟨p,hp⟩ := add.rangeRestrict.exists_rightInverse_of_surjective add.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨read.comp q,fun x hx y hy ↦ ?_⟩
  let w : P × R := (⟨x,hx⟩,⟨y,hy⟩)
  have same : add (q (add w)) = add w := by
    rw [show q (add w) = p (add.rangeRestrict w) from DFunLike.congr_fun hq (add.rangeRestrict w)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (add.rangeRestrict w))
  have zero := kill (q (add w) - w) (by rw [map_sub,same,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

theorem amalgamate : Amalgamate := by
  intro K _ _ W P R f g _ inj agree overlap
  obtain ⟨h,read⟩ := glue_maps P R f g agree
  have kill (w) (hw : w ∈ P ⊔ R) (zero : h w = 0) : w = 0 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    rw [read x hx y hy] at zero
    have same := (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    have xr := overlap x hx y hy same
    have xy := inj xr hy ((agree x hx xr).symm.trans same)
    rw [xy,twice]
  refine ⟨h,?_,?_,?_⟩
  · intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((P ⊔ R : Submodule (ZMod 2) K).sub_mem hx hy)
      (by rw [map_sub,eq,sub_self]))
  · exact fun x hx ↦ by simpa using read x hx 0 R.zero_mem
  exact fun y hy ↦ by simpa using read 0 P.zero_mem y hy

end GroupOptimization.GeneralDeltaIP.Terminal
