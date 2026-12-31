import GeneralDeltaIP.MarkBound.Count
import GeneralDeltaIP.MarkCompare.Repair
import GeneralDeltaIP.MarkThin.Results
import GeneralDeltaIP.MarkCompress.Results
import GeneralDeltaIP.MarkRead.Results
import GeneralDeltaIP.MarkTransfer.Results

/-! # Linked bad blocks from the regular exterior theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem bounded : Bounded := by
  intro ext k a
  let n := k + 2 * (4 * a + 12) + 1
  obtain ⟨l,hl⟩ := ext n (by omega)
  obtain ⟨b,hb⟩ := thin (8 * a) l
  refine ⟨b,?_⟩
  intro ι C _ _ B P p I M hc hk sys cost bad link
  by_contra! big
  obtain ⟨e,_,reads⟩ := represent B P p I M hc sys bad
  have full := transfer B P p I M e sys link reads
  obtain ⟨X,r,comp,sep,tri,h⟩ := compress (center B I) p M e reads full
  have hr := (regularDistance_project_le (center B I) X).trans cost
  obtain ⟨R,hR,d,eq,loss⟩ := repair _ _ _ a hr (fun c _ _ hx ↦ (tri c).relation hx) h
  have m : b ≤ (univ : Finset ↥M).card := by simpa using big.le
  obtain ⟨L,sub,size,recovered⟩ := hb R r univ m sep eq loss
  obtain ⟨V,near,ex⟩ := hl R r L hR size
    (fun c hc d hd ↦ sep c (sub hc) d (sub hd)) (fun c _ ↦ (tri c).1)
    (fun c hc ↦ eq c (sub hc)) recovered
  have := count B p I M X e r V L sys.pins bad reads comp ex
  have := distance_triangle (project (center B I) X) R V
  omega

end GroupOptimization.GeneralDeltaIP.Mark
