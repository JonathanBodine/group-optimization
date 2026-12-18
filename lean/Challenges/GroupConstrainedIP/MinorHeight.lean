module

public import Mathlib
public import Challenges.Model

/-!
# Normalized maximal minors of a rational subspace
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Circuits

open Matrix Finset

variable {ι κ : Type}

/-- Change scalars to ℝ for Theorem 5.1 and the heights of Theorem 10.1. -/
def realMat (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (Int.castRingHom ℝ)

/-- The real column span used to compute μ in Theorem 10.1. -/
def columns [Fintype κ] (A : Matrix ι κ ℤ) :=
  LinearMap.range (realMat A).mulVecLin

/-- The height μ(U) in Theorem 10.1 and Corollary E.4. For rational U the set
below is a singleton. A basis change scales all maximal minors by a common factor.
Repeated rows give zeros, and the empty determinant gives μ(0) = 1. -/
noncomputable def μ [Fintype ι] (U : Submodule ℝ (ι → ℝ)) : ℕ :=
  sSup {h | ∃ (r : ℕ) (B : Matrix ι (Fin r) ℤ),
    LinearIndependent ℝ (realMat B).col ∧ columns B = U ∧
    let minor := fun I : Fin r → ι ↦ (B.submatrix I id).det.natAbs
    h = univ.sup minor / univ.gcd minor}

end Circuits

end GroupOptimization
