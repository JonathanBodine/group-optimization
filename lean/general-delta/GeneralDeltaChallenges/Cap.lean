import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Normalized full minors of rational spaces

The labels need no order. We use all lists of columns of length equal to the
number of rows. Permutations do not change magnitudes, and repeated indices
contribute zeros, irrelevant to the gcd and omitted from the spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Finset

variable {ι : Type} {r : ℕ}

/-- Rational row space of an integral matrix. -/
def rowSpace (A : Matrix (Fin r) ι ℤ) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)

/-- The integral rows are a basis over ℚ. They need not generate the integer lattice. -/
def Presents (A : Matrix (Fin r) ι ℤ) (L : Submodule ℚ (ι → ℚ)) : Prop :=
  LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row ∧ rowSpace A = L

/-- Magnitude before gcd normalization. In rank zero the empty determinant is one. -/
def magnitude (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) : ℕ :=
  (A.submatrix id I).det.natAbs

variable [Fintype ι]

/-- Content of the list of full minors. -/
def content (A : Matrix (Fin r) ι ℤ) : ℕ := univ.gcd (magnitude A)

/-- Primitive absolute Plücker coordinate on an ordered list of labels. -/
def normalized (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) : ℕ :=
  magnitude A I / content A

/-- The nonzero normalized full minors, with no multiplicities. -/
def matrixSpectrum (A : Matrix (Fin r) ι ℤ) : Set ℕ :=
  {d | d ≠ 0 ∧ ∃ I, normalized A I = d}

/-- Spectrum of a rational subspace, witnessed by an integral row basis. -/
def spectrum (L : Submodule ℚ (ι → ℚ)) : Set ℕ :=
  {d | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ d ∈ matrixSpectrum A}

/-- The cap is the largest entry of the finite, nonempty spectrum. -/
def rho (L : Submodule ℚ (ι → ℚ)) : ℕ := sSup (spectrum L)

/-- An integral presentation with every normalized full minor at most `D`. -/
def AtMost (L : Submodule ℚ (ι → ℚ)) (D : ℕ) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ ∀ I, normalized A I ≤ D

end GroupOptimization.GeneralDeltaIP.Cap
