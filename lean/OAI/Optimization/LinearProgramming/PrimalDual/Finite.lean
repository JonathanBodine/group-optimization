import OAI.Optimization.LinearProgramming.PrimalDual.Matrix
import OAI.Optimization.LinearProgramming.PrimalDual.Ray
import OAI.Optimization.LinearProgramming.Farkas.Basic
import GroupOptimization.LP.Core
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! Fin-indexed data for the two feasibility calls, with the order of every block fixed. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PrimalDual

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Prepend a finite block to an ordinal-indexed family. -/
def consFinEquiv {S : Type} {m n : ℕ} (e : S ≃ Fin n) : Fin m ⊕ S ≃ Fin (m+n) :=
  (Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv

/-- Enumerate the rows in the proof's five-block order. Each application is executable
through sums and offsets, including the last row when a preceding block is empty. -/
def jointRowEquiv (m d : ℕ) : JointRow (Fin m) (Fin d) ≃ Fin (m+(m+(d+(d+1)))) :=
  consFinEquiv (consFinEquiv (consFinEquiv (consFinEquiv finOneEquiv.symm)))

def finJointMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K) :
    Matrix (Fin (m+(m+(d+(d+1))))) (Fin (d+m)) K :=
  (jointMatrix A b c).submatrix (jointRowEquiv m d).symm finSumFinEquiv.symm

def finJointRhs {m d : ℕ} (b : Fin m → K) (c : Fin d → K) : Fin (m+(m+(d+(d+1)))) → K :=
  jointRhs b c ∘ (jointRowEquiv m d).symm

end PrimalDual
end LinearProgramming
end Optimization
end OAI
