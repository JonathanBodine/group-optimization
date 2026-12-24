import TrimodularChallenges.CapsRemoval
import TrimodularIP.Caps.PublicSpokes
import TrimodularIP.Caps.Remove
import TrimodularIP.Linkage.ShiftContract

/-! # Claim 7.E with an explicit identification of the two charts -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

theorem removingMarkedTriple : RemovingMarkedTriple := by
  intro A h hx hl T hm p hp hpT hs
  have ht := h.noTwo_iff.mpr (no_two h.localData hx)
  have hc : Caps.Complete h.localData := fun i hi j hj hn ↦
    (h.linked_iff ht hi hj hn).mp (hl i hi j hj hn)
  have hT : T ⊆ A.I := by
    obtain ⟨_,_,_,he⟩ := hm
    rw [← he]
    exact filter_subset _ _
  have L : Caps.Leaves A.D A.F A.I T p := by
    refine ⟨hp,hT,hpT,fun i hi ↦ ?_⟩
    obtain ⟨a,ha⟩ := hs i hi
    exact ⟨a,(h.spoke_iff T p i a).mp ha⟩
  obtain ⟨q,ι,κ,fi,fk,D,F,γ,I,s,h',R⟩ := Caps.remove L hx hc ((h.marked_iff T).mp hm)
  obtain ⟨x,hb,m,hL,he⟩ := h.originMap s h'
  obtain ⟨T',ht',_⟩ := corresponding s hT
  refine ⟨thirdStep q,R.distinct,R.vertex.1,R.vertex.2,(wt_eval _ _ _).symm.trans R.face,
    A.rebase D F γ I x,hb,R.excludes,m,⟨T',?_,mt (hb.marked_iff T').mp (R.unmark _ ht')⟩,?_⟩
  · exact ⟨ht'.1,ht'.2.1,fun i ↦ by rw [he]; exact ht'.2.2 i⟩
  intro a ha hn
  obtain ⟨b,hf,eq,cover⟩ := R.keep a ha
    (fun e ↦ hn fun i hi ↦ (h.through_iff a i).mpr (e i hi))
  refine ⟨b,hf,fun y ↦ ?_,fun i ↦ ?_⟩
  · rw [hL]
    exact eq y
  rw [he,h.through_iff,hb.through_iff]
  exact cover i

end GroupOptimization.TrimodularIP
