import GeneralDeltaIP.ShoreSubblock.Results
import GeneralDeltaIP.ShorePartition.Results
import GeneralDeltaIP.ShoreRefineCode.Results
import GeneralDeltaIP.ShoreRelated.Results

/-! # The computed refinement admits private blocks and preserves every graphic view -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

theorem refineCode : RefineCode := refineCodeOf related

theorem refines : Refines := by
  intro n S T L part good fine
  obtain ⟨t,desc⟩ := partitionRefined part fine
  have facts (k) : PortChart.ready (segment L (T k) true) (segment L (T k) false) ∧
      ∃ (i : Fin n) (d : Domain T k → Domain S i), label S i ∘ d = label T k ∧
        modTwo (segment L (T k) true) = copies (modTwo (segment L (S i) true)) d := by
    obtain ⟨i,A,eq,piece⟩ := desc k
    suffices h : ∀ (Y : Finset (Fin n)), Y = A.image (label S i) →
        PortChart.ready (segment L Y true) (segment L Y false) ∧
        ∃ (a : Fin n) (d : Fin Y.card → Domain S a), label S a ∘ d = Y.orderEmbOfFin rfl ∧
          modTwo (segment L Y true) = copies (modTwo (segment L (S a) true)) d from h _ eq
    rintro Y rfl
    obtain ⟨ready,d,h,eq⟩ := subblock L (S i) A (good i) piece
    exact ⟨ready,i,d,h,eq⟩
  refine ⟨t,fun i ↦ (facts i).1,?_⟩
  rintro W ⟨V,fin,R,view⟩
  refine ⟨V,fin,R,view.covers,view.extendsTo,?_⟩
  intro k f zero
  obtain ⟨i,d,h,eq⟩ := (facts k).2
  obtain ⟨a,z,read⟩ := view.read i (f.comp (Replication.read Bin d))
    (fun u hu ↦ zero _ (by rw [eq]; exact ⟨u,hu,rfl⟩))
  exact ⟨a,z,fun w x hx ↦ by rw [← h]; exact read w x hx⟩

end GroupOptimization.GeneralDeltaIP.Shore
