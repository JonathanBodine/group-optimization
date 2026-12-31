import GeneralDeltaIP.GridBundle.Whole
import GeneralDeltaIP.GridExtract.Results
import GeneralDeltaIP.GridOrdered.Results

/-! # Bundles at high nullity in the binary grid class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem bundleExtraction : BundleExtraction := by
  intro n d hn hd
  let m := 2*d - 1
  obtain ⟨r,order⟩ := orderedCircuits n (1 + (m-1)*m) hn
  refine ⟨r+1,by omega,?_⟩
  intro E _ U exc big
  have pos : 0 < (Set.univ : Set E).ncard := by unfold nullity at big; omega
  obtain ⟨e,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨C,h⟩ := order U e exc (by omega)
  obtain ⟨A,P,size,p⟩ := extractBlocks U C e m (by unfold m; omega) h
  obtain ⟨Q,_,count,b,ε,_,same⟩ := levelBlocks U A P d p (by unfold m at size; omega)
  exact ⟨Q,count,blockBundle U A Q ε b same⟩

end GroupOptimization.GeneralDeltaIP.Grid
