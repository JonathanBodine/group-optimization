import GeneralDeltaChallenges.DeviceInputs
import GeneralDeltaIP.DeviceWords.Basic

/-! # Equations of the zero fiber descend to input forms -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Matrix Relations Function
open scoped Classical

theorem givesForm : GivesForm := by
  intro E I _ _ R full x hx
  let r := (marks E I).comp R.subtype
  have top : LinearMap.range r = ⊤ := by
    unfold r
    rw [LinearMap.range_comp,Submodule.range_subtype,full]
  obtain ⟨p,hp⟩ := r.exists_rightInverse_of_surjective top
  let read := (phys E I).comp (R.subtype.comp p)
  refine ⟨(dotProductBilin (ZMod 2) (ZMod 2) x).comp read,?_⟩
  intro v hv
  let w := p (marks E I v)
  have eq : marks E I w.val = marks E I v := DFunLike.congr_fun hp (marks E I v)
  have zero : phys E I (v - w.val) ∈ fiberZero R :=
    ⟨_,⟨R.sub_mem hv w.property,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩,rfl⟩
  have dot := mem_dual.mp hx _ zero
  rw [dotProduct_comm,map_sub,dotProduct_sub,sub_eq_zero] at dot
  exact dot

theorem Inputs.equations_independent {E I C : Type} [Fintype E] {t : E → C}
    {u : I → C} {R : Relations.Rel E I} (h : Inputs t u R) :
    Clique.Independent (dual (fiberZero R)) t := by
  intro A x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  obtain ⟨v,⟨hv,zero⟩,rfl⟩ := hy
  refine ⟨_,⟨h.blocks A v hv,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    have m : v (.inr i) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    change ((Sum.elim t u) ⁻¹' A).indicator v (.inr i) = 0
    simp [Set.indicator,m]
  funext e
  change ((Sum.elim t u) ⁻¹' A).indicator v (.inl e) =
    (t ⁻¹' A).indicator (phys E I v) e
  by_cases he : t e ∈ A <;> simp [he,phys]

end GroupOptimization.GeneralDeltaIP.Device
