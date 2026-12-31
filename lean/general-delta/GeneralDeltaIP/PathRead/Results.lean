import GeneralDeltaChallenges.PathTape
import GroupOptimization.Tape.Output

namespace GroupOptimization.GeneralDeltaIP.PathTest

open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths
open Turing.MultiTapeTM

theorem readOutput : ReadOutput := by
  intro Ω E o h
  change SP E (fun i ↦ Tape.bits (outputBits (o i))) at h
  constructor
  · refine ((h.bitFields.listHead (Run.fixedBits E [])).listHead (Run.no E)).congr fun i ↦ ?_
    simp only [outputBits, encPair_apply, Tape.fields_frame, encBits_apply, List.headD_cons]
  · refine h.outputIntegers.congr fun i ↦ ?_
    rw [Tape.integers_output, Value.list_map]
    rfl

end GroupOptimization.GeneralDeltaIP.PathTest
