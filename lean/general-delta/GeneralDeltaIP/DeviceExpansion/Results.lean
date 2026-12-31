import GeneralDeltaChallenges.DeviceFeed
import GeneralDeltaIP.DeviceInputs.Results

/-! # Enumerating the detected forms and expanding a supplied space -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations
open scoped Classical

theorem allForms : AllForms := by
  intro E I C _ _ _ t R
  let _ := Fintype.ofInjective (fun a : Form I ↦ (a : Bits I → ZMod 2)) DFunLike.coe_injective
  let M := {p : C × Form I // Detected R (t ⁻¹' {p.1}) p.2}
  refine ⟨M,inferInstance,fun j ↦ j.val.1,fun j ↦ j.val.2,?_,?_⟩
  · intro i a
    constructor
    · exact fun h ↦ ⟨⟨(i,a),h⟩,rfl,rfl⟩
    rintro ⟨j,rfl,rfl⟩
    exact j.property
  exact fun j k hs hg ↦ Subtype.ext (Prod.ext hs hg)

theorem expandForms : ExpandForms := by
  intro E I M C _ _ _ _ t u R s g h L Q
  obtain ⟨f,eq,ker⟩ := recordForms t u R s g h L
  have same : feed R ((Q.map (LinearMap.pi g)).comap (LinearMap.pi g)) = feed R Q := by
    apply le_antisymm
    · rintro _ ⟨v,⟨hv,hg⟩,rfl⟩
      obtain ⟨z,hz,agree⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp
        (Submodule.mem_comap.mp hg))
      obtain ⟨w,hw,rfl⟩ := h.choose z
      have diff : phys E I (v - w) ∈ fiberZero R := by
        rw [← ker]
        refine ⟨⟨_,R.sub_mem hv hw,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub,map_sub,eq v hv,eq w hw,agree,sub_self]
      obtain ⟨x,⟨hx,zero⟩,val⟩ := diff
      refine ⟨x+w,⟨R.add_mem hx hw,Submodule.mem_comap.mpr ?_⟩,?_⟩
      · rwa [map_add,LinearMap.mem_ker.mp zero,zero_add]
      rw [map_add,val,map_sub,sub_add_cancel]
    rintro _ ⟨v,⟨hv,hq⟩,rfl⟩
    exact ⟨v,⟨hv,Submodule.mem_comap.mpr (Submodule.mem_comap.mpr
      ⟨_,Submodule.mem_comap.mp hq,rfl⟩)⟩,rfl⟩
  refine ⟨same,I,C,inferInstance,inferInstance,t,u,R,s,g,h,L,?_,same.symm⟩
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

end GroupOptimization.GeneralDeltaIP.Device
