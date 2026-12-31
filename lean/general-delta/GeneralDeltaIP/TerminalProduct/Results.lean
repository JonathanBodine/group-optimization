import GeneralDeltaIP.TerminalFind.Results
import GeneralDeltaIP.TerminalBudget.Results
import GeneralDeltaIP.TerminalStrong.Results
import GeneralDeltaIP.TerminalShorten.Results

/-! # Strongly polynomial signed comparison from arbitrary generators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

theorem strongOfBits : StrongOfBits := strongOfBitsOf shorten

theorem comparison : Compare := by
  intro D a
  let t := level D a
  obtain ⟨q,d,e,run⟩ := strongOfBits D a _ (find D a)
  refine ⟨limit t t,q,d,e,?_⟩
  intro r n H cap near
  obtain ⟨time,y,exec,calls,steps,bits,ans⟩ := run H cap near
  exact ⟨time,y,exec,calls,steps,bits,finish t t _ _ _ ans⟩

theorem uniform : Uniform := by
  intro D pos
  obtain ⟨a,dist⟩ := boundedDistance D pos
  obtain ⟨K,q,d,e,run⟩ := comparison D a
  exact ⟨K,q,d,e,fun H cap ↦ run H cap (dist _ (Cap.rho_le_iff.mp cap))⟩

end GroupOptimization.GeneralDeltaIP.Terminals
