import GeneralDeltaIP.AstraDisk.Topological
import GeneralDeltaIP.AstraDisk.LastCompression
import GeneralDeltaIP.AstraDisk.Realized

/-! # The compression theorems with the topological hypotheses and geometric outputs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open scoped Classical

theorem drawCompass : DrawCompass := by
  intro p a b large E _ U side lacks given grow
  obtain ⟨s,flip,B,mono,k⟩ := findCompass p a b large U side lacks given grow
  refine ⟨s,flip,B,mono,?_⟩
  intro m
  obtain ⟨I,i,T,V,h,w,l,g,d⟩ := k m
  exact ⟨I,i,T,V,h,w,l,g,Extraction.topological.mp d⟩

theorem drawConfiguration : DrawConfiguration := by
  intro E _ U h data grow
  obtain ⟨s,disk,mono,k⟩ := deepOrApex U h (fun i ↦ Extraction.topological.mpr (data i)) grow
  exact ⟨s,disk,mono,fun m ↦ (k m).realize⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
