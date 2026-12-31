import GeneralDeltaChallenges.PortEncode
import GeneralDeltaIP.PortChartLift.Results
import GeneralDeltaIP.PortNormalize.Results
import GeneralDeltaIP.PortOrderCode.Results
import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.SignLoop.Results

namespace GroupOptimization.GeneralDeltaIP.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

theorem signTableOK : SignTableOK := by
  intro n r A valid supp
  obtain ⟨T, tu, red⟩ := lift A valid supp
  have signable : SignTable.Signable (orderCols A) := by
    refine ⟨T.submatrix id finSumFinEquiv.symm, tu.submatrix _ _, ?_⟩
    exact congrArg (fun M ↦ M.submatrix id finSumFinEquiv.symm) red
  obtain ⟨modTwo, _, test⟩ := SignTable.signing (orderCols A)
  refine normalize_ok A ((SignTable.signed (orderCols A)).submatrix id finSumFinEquiv)
    ((test.mp signable).submatrix _ _) ?_
  have h := congrArg (fun M ↦ M.submatrix id finSumFinEquiv) modTwo
  refine h.trans ?_
  ext i j
  simp [orderCols]

theorem signCode : SignCode := by
  intro Ω src n r A unit size arg
  have seed := bitData_iff.mp unit
  have width := bitData_iff.mp size
  have data := bitData_iff.mp arg
  have ordered := Binary.map seed (width.pair data) fun _ h ↦ orderCode (A := A) h.fst h.snd
  have cols := Binary.map seed width fun E h ↦ h.add (Run.const E 3)
  have result := SignTable.signedCode (A := fun i ↦ orderCols (A i)) seed cols ordered
  exact bitData_iff.mpr (Binary.map seed (width.pair result) fun _ h ↦
    normalizeCode (T := fun i ↦ SignTable.signed (orderCols (A i))) h.fst h.snd)

end GroupOptimization.GeneralDeltaIP.PortChart
