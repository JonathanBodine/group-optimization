import GeneralDeltaIP.PortChoice.Results
import GeneralDeltaIP.PortApplySigns.Results
import GeneralDeltaIP.PortFull.Results
import GeneralDeltaIP.PortReader.Results
import GeneralDeltaIP.PortNormalize.Results
import GeneralDeltaIP.PortChartLift.Results
import GeneralDeltaIP.PortJoin.Results
import GeneralDeltaIP.PortAdapter.Results
import GeneralDeltaIP.PortSupported.Results

/-! # Recovering a private block from binary and rational data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

theorem realize : Realize := by
  intro E _ r A Q P tu valid clean spans
  obtain ⟨X,sub,total⟩ := signChoice A Q P tu clean spans
  obtain ⟨good,⟨q,p⟩,reduce⟩ := applySigns A Q P X tu sub total
  have exact : (A.alter X).proper :=
    full _ good (by rw [reduce]; exact valid) (by rw [q]; exact clean.2.2.2)
  obtain ⟨x,y,ok⟩ := reader exact.1 exact.2
  exact ⟨_,ok,q,p⟩

theorem obtainBoard : Obtain := by
  intro E _ r A Q P valid reg clean spans
  obtain ⟨T,tu,eq⟩ := lift A valid reg
  obtain ⟨signed,red⟩ := normalize_ok A T tu eq
  exact realize _ _ _ signed (by rwa [red]) clean (by rwa [red])

theorem plug : Plug := plugOf adapter

theorem supported_table : Supported := supportedOf plug

end GroupOptimization.GeneralDeltaIP.PortChart
