import GeneralDeltaIP.WiredSheet.Results
import GeneralDeltaIP.PaddedCover.Results
import GeneralDeltaIP.PatchScores.Results

/-! # Uniform sheet models when every negative walk is long -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem longSheets : LongSheets := by
  intro d q A
  obtain ⟨l,cover⟩ := paddedCover q
  obtain ⟨R,scores⟩ := patchScores l (fraction d) (A+1) (Hull.frac_pos d) (by positivity)
  obtain ⟨K,long⟩ := cover R
  refine ⟨l,K,?_⟩
  intro N h V _ D T B rep path face pack high
  have pad := long D.graph univ (Mirror.Stable.univ _) pack high
  obtain ⟨E,arc,blk,good,coh⟩ := scores D.graph pad D.Arc D.Blocked (fun _ _ ↦ Or.inl)
  exact wiredSheet D T B rep path face E arc blk good coh

end GroupOptimization.GeneralDeltaIP.Gain
