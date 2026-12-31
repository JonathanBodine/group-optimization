import GeneralDeltaIP.SlotAdvise.Results
import GeneralDeltaIP.SlotUniform.Results
import GeneralDeltaIP.SlotDirect.Results

/-! # A bounded table suffices for all local choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

theorem adviceExists : AdviceExists := by
  rintro s r n m k g T hs hm ⟨b,x,hx⟩
  obtain ⟨y,ok,dir,mv⟩ := direct g x hx.2
  have src : accepts g T b y := ⟨fun i ↦ move_fits (hx.1 i) (mv i),ok⟩
  obtain ⟨z,done,mv',rule⟩ := uniform g y ok dir
  choose G read using fun A ↦ adviseAt hs hm src mv' (rule A)
  refine ⟨G,b,z,⟨fun i ↦ move_fits (src.1 i) (mv' i),done⟩,?_⟩
  intro i
  exact read _ i (mem_filter.mpr ⟨mem_univ _,(sameActive (src.1 i).2.1).symm⟩)

end GroupOptimization.GeneralDeltaIP.PathSlots
