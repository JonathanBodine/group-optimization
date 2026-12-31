import GeneralDeltaChallenges.PortBlockProgram
import GeneralDeltaIP.PortChart.Results
import GeneralDeltaIP.PortAlterCode.Results
import GeneralDeltaIP.PortProgram.Results

/-! # Orient both rational spaces and solve for the readers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

theorem alignOf (get : Readers) : Align := by
  intro Ω E n r q p A U V tab left right good
  have fullMat := matCode (A := A) tab
  obtain ⟨X,mask,agree⟩ := PortSign.locate (A := fun i ↦ (A i).T)
    (B := U) (C := fun i ↦ (A i).mat) (D := V) tab.snd.fst.len tab.fst left fullMat right
    (fun i ↦ signChoice _ _ _ (good i).1 (good i).2.2.1 (good i).2.2.2)
  let T := fun i ↦ (A i).alter (X i)
  have data := alterCode (A := A) tab mask
  have ok (i) := applySigns _ _ _ _ (good i).1 (agree i).1 (agree i).2
  have proper (i) : (T i).proper := by
    obtain ⟨tu,⟨sub,_⟩,red⟩ := ok i
    apply full _ tu
    · rw [red]
      exact (good i).2.1
    rw [sub]
    exact (good i).2.2.1.2.2.2
  obtain ⟨x,y,cx,cy,ok'⟩ := get (A := T) data proper
  exact ⟨fun i ↦ ⟨(T i).T,(T i).a,(T i).b,x i,y i⟩,data.both (cx.both cy),
    fun i ↦ ⟨ok' i,(ok i).2.1.1,(ok i).2.1.2⟩⟩

end GroupOptimization.GeneralDeltaIP.PortChart
