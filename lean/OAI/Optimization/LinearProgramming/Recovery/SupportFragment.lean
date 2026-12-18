import OAI.Optimization.LinearProgramming.Recovery.SupportInit
import OAI.Optimization.LinearProgramming.RAM.CallableOddLeaf
import OAI.Optimization.LinearProgramming.RAM.CallableOddCalls
import OAI.Optimization.LinearProgramming.RAM.CallableControl

/-! The LP's marked-coordinate loop in ordinary relocatable RAM code. The persistent
support and pointers use the encoded odd caller bank. A call may replace the entire even
callee bank. Its returned tag is explicitly stored in the caller's decision register. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace SupportRAM

open RAM RAM.Callable
open _root_.OAI.Optimization.LinearProgramming.Geometry (deleteCoordinates)

abbrev outerLeaf := Odd.leaf

def markedIteration (call : Fragment) : Fragment := (outerLeaf clear).seq
  (call.seq ((outerLeaf applyReply).seq (outerLeaf advance)))

def markedLoop (call : Fragment) : Fragment := Fragment.loop (Odd.cond (.addrLT 152 150)) (markedIteration call)

def markedSearch (call : Fragment) : Fragment := (outerLeaf initFlags).seq (markedLoop call)

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

end SupportRAM
end Recovery
end LinearProgramming
end Optimization
end OAI
