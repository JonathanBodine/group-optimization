import GeneralDeltaIP.RepairEnd.Results
import GeneralDeltaIP.RepairEven.Results
import GeneralDeltaIP.RepairMarks.Results
import GeneralDeltaIP.RepairLong.Results
import GeneralDeltaIP.RepairFind.Results
import GeneralDeltaIP.RepairBlocks.Results

/-! # Repair of an even relation at bounded witness rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem endRepair : EndRepair := endRepair_of_rules activeIdentity evenExtension maxClean

theorem reduceOrFinish : ReduceOrFinish := by
  intro E M _ _ T n even lim
  by_cases short : ∀ x, Pair.Elementary T x → size (output E M) x ≤ longBound n
  · by_cases small : ∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ cleanBound n
    · exact .inl (endRepair T n even short small)
    push Not at small
    obtain ⟨L,sec,clean,high⟩ := small
    obtain ⟨J,inst,P,blocks,many⟩ := findBlocks T L _ n lim sec ((markIdentities L).mp clean) high
    obtain ⟨pos,i,low⟩ := blockStep T _ P n lim blocks many
    have dim := (addFlag T _ P blocks i).2
    refine .inr ⟨_,evenFlag T _ even (blocks.pair i),n-1,by omega,low,?_⟩
    rw [distance_of_le le_sup_left,dim]
    omega
  push Not at short
  obtain ⟨x,elem,long⟩ := short
  obtain ⟨R,sub,s,pos,le,dim,low⟩ := longStep T _ n lim x elem long
  refine .inr ⟨R,fun y hy ↦ even y (sub hy),n-s,by omega,low,?_⟩
  rw [distance_comm,distance_of_le sub,dim]
  omega

theorem evenRepair : EvenRepair := evenRepair_of_reduce reduceOrFinish

end GroupOptimization.GeneralDeltaIP.PairRepair
