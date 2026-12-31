import GeneralDeltaIP.FlowGlue.ReadCode
import GeneralDeltaIP.FlowGlue.Solve

/-! # Scalar optimization and cut certificates for signed tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Glue
open scoped Classical

theorem flowGlue : FlowGlue := by
  intro r g Ω src n s p L A T d hs _ ha hm hd _ ok
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have menu := bitData_iff.mp hm
  obtain ⟨D,h,good⟩ := batch seed menu ok
  let P := fun i ↦ setup (ok i) (good i)
  obtain ⟨yes,u,t,hu,ht,opt,valid⟩ :=
    solve P seed (bitData_iff.mp hd) h (bitData_iff.mp ha)
  obtain ⟨x,hx,base⟩ := Glue.decode seed menu h hu ok good opt
  refine ⟨yes,x,fun i ↦ quote (t i),bitData_iff.mpr (hx.pair ht),fun i ↦ ⟨?_,?_⟩⟩
  · exact fun e ↦ success (ok i) (good i) (opt i) e (valid i e) (base i e)
  intro y hy
  obtain ⟨v,hv,_⟩ := route (good i) y
  exact ((opt i).2 v hv.binary ((hv.equations (P i) (ok i)).mpr hy)).1

end GroupOptimization.GeneralDeltaIP.Flow.Tables
