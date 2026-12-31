import GeneralDeltaChallenges.QuotientList
import GeneralDeltaIP.DeviceFeed.Results
import GeneralDeltaIP.DeviceExpansion.Results

/-! # Recovering a space from the inputs attained by its words -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Relations Device

theorem feed_eq : Feed := by
  intro E I R U lower upper
  apply le_antisymm
  · rintro _ ⟨v,⟨hv,mem⟩,rfl⟩
    obtain ⟨w,⟨hw,hwU⟩,same⟩ := Submodule.mem_comap.mp mem
    have zero : v - w ∈ LinearMap.ker (marks E I) := by
      rw [LinearMap.mem_ker,map_sub,same,sub_self]
    have diff : phys E I (v - w) ∈ U := lower ⟨_,⟨R.sub_mem hv hw,zero⟩,rfl⟩
    rw [map_sub] at diff
    simpa only [sub_add_cancel] using U.add_mem diff (Submodule.mem_comap.mp hwU)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := upper hx
  exact ⟨v,⟨hv,Submodule.mem_comap.mpr ⟨v,⟨hv,hx⟩,rfl⟩⟩,rfl⟩

theorem extract : Extract := by
  intro E I C _ _ _ U t u R inputs lower upper
  obtain ⟨M,inst,s,g,catalog⟩ := allForms t R
  obtain ⟨f,list,eq,ker⟩ := inputList t u R s g inputs catalog
  refine ⟨M,inst,s,f,list,ker,?_⟩
  have compression := (expandForms t u R s g inputs catalog (spanInput R U)).2
  rw [← inputs.map_feed _ eq,feed_eq R U lower upper] at compression
  exact compression

end GroupOptimization.GeneralDeltaIP.QuotientDevice
