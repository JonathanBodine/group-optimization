import GeneralDeltaIP.FocusCenter.Basic

/-! # A simplified center gives a view of the partition -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Function Block

theorem ports_zero {E : Type} {U : Space E} {R : Set E} (hr : Simplifies U R)
    (S : Set E) {x : Bits E} (hx : x ∈ U) :
    Set.EqOn (restrictCoords (ZMod 2) R x) 0 (ports U S R) ↔ Set.EqOn x 0 S := by
  refine ⟨?_,fun zero j hj ↦ hj x hx zero⟩
  intro zero i hi
  rcases hr.cover i with dead|⟨j,hj,same⟩
  · exact dead x hx
  have port : (⟨j,hj⟩ : R) ∈ ports U S R :=
    fun y hy vanish ↦ (same y hy).symm.trans (vanish hi)
  exact (same x hx).trans (zero port)

theorem viewCenter : ViewCenter := by
  intro E C _ _ U p D R hp hr
  obtain ⟨g,into,fixed,block,kill⟩ := Clearing.projection hp
  refine ⟨(restrictCoords (ZMod 2) R).comp g,?_,?_,?_⟩
  · have eq : U.map g = center U D := by
      refine le_antisymm ?_ (fun x hx ↦ ⟨x,hx.1,fixed x hx⟩)
      rintro _ ⟨x,hx,rfl⟩
      exact into x hx
    rw [Submodule.map_comp,eq]
    rfl
  · intro j
    exact ⟨p j.val,fun _ _ zero ↦ zero rfl⟩
  intro x hx c
  rw [LinearMap.comp_apply,ports_zero hr _ (into x hx),block]
  refine ⟨fun mem ↦ ⟨mem,LinearMap.mem_ker.mpr ?_⟩,fun h ↦ h.1⟩
  rw [LinearMap.comp_apply,kill c _ mem Set.support_indicator_subset,map_zero]

end GroupOptimization.GeneralDeltaIP.Focus
