import GeneralDeltaChallenges.GridReduction
import GeneralDeltaIP.GridFewest.Results
import GeneralDeltaIP.GridMany.Results

/-! # From arbitrary width to a controlled witness in an excluded-minor class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem linkedReduction_of_both (both : BothPolarities) : LinkedReduction := by
  intro bound n hn
  obtain ⟨g,mono,pos,controlled⟩ := fewestControlled (gradient n)
  obtain ⟨b,limit⟩ := bound (n+1) g (by omega) mono pos
  refine ⟨b+4,?_⟩
  intro E _ U excluded
  by_contra! wide
  obtain ⟨T,size,linked⟩ := manyTerminals U (b+4) (by omega) wide
  obtain ⟨F,iF,W,R,count,h⟩ := fewest excluded linked
  have upper := limit W R (both _ W h.omitted) (controlled W R h) h.linked
  omega

theorem rational_of_binary (binary : BinaryGrid) : ExcludedBound := by
  intro D _ n hn
  obtain ⟨w,h⟩ := binary n hn
  exact ⟨w,fun L _ ↦ h (modTwo L)⟩

end GroupOptimization.GeneralDeltaIP.Grid
