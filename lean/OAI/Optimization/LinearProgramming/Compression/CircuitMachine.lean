import GroupOptimization.LP.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Scalar arithmetic expressions and their straight-line execution on the paper's RAM. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM

/-- Expressions for a layer of an arithmetic circuit. Reads address the
preceding layer, so shared results need not be recomputed. -/
inductive ArithExpr (ι : Type*) where
  | zero
  | one
  | read (i : ι)
  | neg (e : ArithExpr ι)
  | add (a b : ArithExpr ι)
  | mul (a b : ArithExpr ι)

namespace ArithExpr

variable {ι K : Type*}

def eval [Ring K] (v : ι → K) : ArithExpr ι → K
  | .zero => 0
  | .one => 1
  | .read i => v i
  | .neg e => -(e.eval v)
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

end ArithExpr

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

end Compression
end LinearProgramming
end Optimization
end OAI
