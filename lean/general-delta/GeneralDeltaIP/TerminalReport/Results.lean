import GeneralDeltaChallenges.TerminalProduct
import GeneralDeltaIP.TerminalClique.Results
import GeneralDeltaIP.TerminalFrame.Results
import GeneralDeltaIP.TerminalLayout.Results
import GeneralDeltaIP.TerminalLists.Results
import GeneralDeltaIP.BitPrograms.Results

/-! # Returning the explicit private partition, matrices and terminal masks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem report : Report := by
  intro q Ω src z n L units dim data ok
  choose side y rep eq using ok
  have again := rep
  choose S p D e f t F A part valid numbered panel simple root pack allowed stack space wing cap dyad input
    using rep
  have arg := (bitData_iff.mp data).congr eq
  have raw := arg.snd.congr input
  have names : Binary src (fun i ↦ lists (A i)) :=
    Binary.map (bitData_iff.mp units) ((bitData_iff.mp dim).pair raw.snd.snd.snd.fst)
      fun _ w ↦ listsCode (A := A) w.fst w.snd
  let frame i := make (S i) (F i).M ((F i).back (A i)) (rows (A i))
  have code : Binary src (fun i ↦ (frame i).encode) :=
    raw.fst.pair (names.pair raw.snd.snd.snd.snd)
  refine bitRun_iff.mpr ((arg.fst.pair (code.pair arg.snd)).result fun i ↦ ?_)
  have layout := layoutOf (S i) (D i) (e i) (F i) (A i) (part i) (valid i) (numbered i)
    (panel i) (simple i) (allowed i)
  have bound : bounded (rows (A i)) q := pairBound (A i) (pack i) fun j ↦ (layout.2.2.1 j).1
  have fr : (frame i).Valid q := describe _ _ _ _ (part i) layout (stack i).1 bound
  have eL : polar (side i) (L i) = (frame i).space := space i
  exact ⟨side i,frame i,y i,fr,eL,by rw [← eL]; exact again i,rfl⟩

end GroupOptimization.GeneralDeltaIP.Terminals
