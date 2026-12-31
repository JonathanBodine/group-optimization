import GeneralDeltaIP.DeviceDetect.Basic
import GeneralDeltaIP.GroupFresh.Basic

/-! # Elementary equations detect exactly the nonzero forms exposed by pins -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Block Function
open scoped Classical

variable {E I : Type} [Fintype E] {R : Relations.Rel E I} {P : Set E}
    {v : Bits (E ⊕ I)} {a : Form I}

/-- On an elementary support, every nonzero supported equation is the
same word. Its single test is therefore sufficient for lifting. -/
theorem Detection.expose (full : R.map (marks E I) = ⊤) {x : Bits E}
    (elem : Pair.Elementary (dual (fiberZero R)) x) (read : Gives R x a) :
    attainable R (support x) = LinearMap.ker a := by
  have liftAll (z : Bits I) : ∃ w ∈ R, marks E I w = z :=
    show z ∈ R.map (marks E I) from full.symm ▸ Submodule.mem_top
  ext z
  obtain ⟨w,hw,rfl⟩ := liftAll z
  rw [LinearMap.mem_ker,← read w hw]
  refine ⟨fun h ↦ test hw h elem.1 Set.Subset.rfl,fun h ↦ lift hw ?_⟩
  intro y hy sub
  have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 y hy.1 hy.2.1 sub))
  rwa [eq]

theorem detection : Detection := by
  intro E I _ _ R full B a ne
  constructor
  · rintro ⟨_,P,sub,eq⟩
    obtain ⟨z,nz⟩ : ∃ z, a z ≠ 0 := by
      by_contra! all
      exact ne (LinearMap.ext all)
    have mem : z ∈ R.map (marks E I) := by rw [full]; exact Submodule.mem_top
    obtain ⟨v,hv,rfl⟩ := mem
    have witness : ∃ x, Pair.Elementary (dual (fiberZero R)) x ∧
        support x ⊆ P ∧ x ⬝ᵥ phys E I v ≠ 0 := by
      by_contra! zero
      have h := Detection.lift (P := P) hv zero
      rw [eq] at h
      exact nz h
    obtain ⟨x,hx,small,hit⟩ := witness
    refine ⟨x,hx,small.trans sub,?_⟩
    have off (w) (hw : w ∈ R) (zero : a (marks E I w) = 0) : x ⬝ᵥ phys E I w = 0 :=
      Detection.test hw (eq.symm ▸ LinearMap.mem_ker.mpr zero) hx.1 small
    intro w hw
    by_cases zero : a (marks E I w) = 0
    · exact (off _ hw zero).trans zero.symm
    have same := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
    have diff := off (w-v) (R.sub_mem hw hv)
      (by rw [map_sub,map_sub,same _ _ zero nz,sub_self])
    rw [map_sub,dotProduct_sub,sub_eq_zero] at diff
    exact diff.trans (same _ _ hit zero)
  rintro ⟨x,hx,small,read⟩
  exact ⟨ne,_,small,Detection.expose full hx read⟩

end GroupOptimization.GeneralDeltaIP.Device
