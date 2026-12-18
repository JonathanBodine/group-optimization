import OAI.Optimization.LinearProgramming.PriceGame.ControlAssemblyMachine
import OAI.Optimization.LinearProgramming.PriceGame.ControlAssemblySpec
import OAI.Optimization.LinearProgramming.PriceGame.ControlTrialAssemble

/-! The binary program assembles exactly the public data of each completed recursive trial. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native

open ExactQuantumFactoring.BitStackProgram
open States.Mass TrialExecution Trial Wire

/-- The packed frame built from the actually returned child data. -/
def liveFrame {N ne r l : ℕ} (experts : Fin ne → Expert N) (hist : History N)
    (w : Weights ne) (s : NodeRun experts w r l) : AssemblyFrame :=
  ⟨List.ofFn (fun i => packExpert (experts i)), codeInput l hist w, List.ofFn (fun j => codeCall (s.val j))⟩

theorem liveFrame_full {N ne r l : ℕ} (hr : 0 < r) (experts : Fin ne → Expert N)
    (hist : History N) (w : Weights ne) (s : NodeRun experts w r l) :
    let x := liveFrame experts hist w s
    x.calls.length = 2*r ∧ outputWidth r x = N * 2^x.input.level := by
  intro x
  constructor
  · exact List.length_ofFn
  · have h : r < 2*r := by omega
    simp [x, liveFrame, outputWidth, finalRows, codeInput, List.headD_eq_head?_getD, List.head?_drop,
      h, codeCall, length_packTable]

end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
