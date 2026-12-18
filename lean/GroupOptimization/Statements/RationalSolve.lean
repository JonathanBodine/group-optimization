module

public import GroupOptimization.Statements.RationalTape
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace GroupOptimization.RationalSolve

/-- Tape position `i.val * n + j.val` holds `A i j`. -/
def rowMajor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : List ℚ :=
  (List.ofFn fun i ↦ List.ofFn (A i)).flatten

/-- The finite program contains only instructions available without a Boolean oracle. -/
def OracleFree (p : RationalTape.Program) : Prop :=
  p.usesOnly fun | .ask => false | _ => true

end GroupOptimization.RationalSolve
