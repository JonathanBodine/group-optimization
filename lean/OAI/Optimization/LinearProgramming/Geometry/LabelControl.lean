import OAI.Optimization.LinearProgramming.Geometry.OracleSegments
import OAI.Optimization.LinearProgramming.RAM.Loops

/-! Fixed control flow for the geometric label call, including the two terminal tags. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry
namespace LabelControl

open RAM RAM.Block Contract OracleSegments

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An internal address register holds the comparison constant. -/
def marker (m : Memory K) : Memory K := m.putIndex 6 1

def setMarker : Block := .op (.addrConst 6 1)

/-- Execute the Gram and Frank–Wolfe block only following a completed row prefix. -/
def continuation (after : Block) : Segment :=
  .seq (.core setMarker) (.branch (.addrLT 139 6) (.core after) (.core .skip))

theorem continue_success (after : Block) (o : ScalarOracle K) (P : Memory K → Prop)
    (m t : Memory K) (h : Contract.History K) (k : ℕ) (persist : P m)
    (status : m.index 139 = 0) (run : Eval P after (marker m) k t) :
    Runs (continuation after) o P m h (k+3) t h := by
  have put : Eval P setMarker m 1 (marker m) := Eval.op_addrConst _ _ _ persist run.safe_start
  have guard : (Cond.addrLT 139 6).test (marker m) = true := by simp [Cond.test,marker,status]
  simpa only [continuation,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    (Runs.core put o h).seq (Runs.branchTrue (b := .core .skip) guard (Runs.core run o h))

theorem continue_restart (after : Block) (o : ScalarOracle K) (P : Memory K → Prop)
    (m : Memory K) (h : Contract.History K) (persist : P m) (hs : P (marker m))
    (status : m.index 139=1) : Runs (continuation after) o P m h 2 (marker m) h := by
  have put : Eval P setMarker m 1 (marker m) := Eval.op_addrConst _ _ _ persist hs
  have guard : (Cond.addrLT 139 6).test (marker m) = false := by simp [Cond.test,marker,status]
  exact (Runs.core put o h).seq (Runs.branchFalse (a := .core after) guard (Runs.core (.skip hs) o h))

end LabelControl
end Geometry
end LinearProgramming
end Optimization
end OAI
