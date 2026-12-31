import GeneralDeltaIP.PortExport.Atom
import GeneralDeltaIP.PortReplace.Results

/-! # Private primitive circuits produce named external columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem exportGlobalOf (support : Isolated) (single : Export) : ExportGlobal := by
  intro I Y _ _ _ E _ p t P C good z hz
  obtain ⟨b,own⟩ := support P z hz
  have val := single P C good z hz b own
  cases b with
  | inl i =>
    apply permits.mono val
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl (i,j),rfl⟩
  | inr y =>
    apply permits.mono val
    exact Set.singleton_subset_iff.mpr ⟨.inr y,rfl⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
