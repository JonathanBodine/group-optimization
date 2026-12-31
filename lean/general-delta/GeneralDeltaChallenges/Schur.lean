import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Field.Rat

/-! # Full-minor transfer across a private block

In the bounded wing argument of c9bda9ed600fb6d0 we can retain the
columns after private elimination. For each nonsingular choice of private
columns we record the entire set of residual columns at that choice.
Repetitions and order are immaterial to the nonzero magnitudes.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Schur

open Matrix

variable {X Y : Type} {p t q : ℕ}

/-- A private block above the public rows, completed by arbitrary exterior columns. -/
def block (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) :
    Matrix (Fin p ⊕ (Fin t ⊕ Fin q)) (X ⊕ Y) ℚ :=
  fromBlocks A 0 (fromRows B 0) C

def unitFull (A : Matrix (Fin p) X ℚ) : Prop :=
  ∀ I : Fin p → X, (A.submatrix id I).det ≠ 0 → |(A.submatrix id I).det| = 1

def residual (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ) (I : Fin p → X) :
    Matrix (Fin t) X ℚ :=
  B - B.submatrix id I * (A.submatrix id I)⁻¹ * A

def records (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ) : Set (Set (Fin t → ℚ)) :=
  {S | ∃ I, (A.submatrix id I).det ≠ 0 ∧ S = Set.range (residual A B I).col}

def remaining (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → X) :
    Matrix (Fin t ⊕ Fin q) (X ⊕ Y) ℚ :=
  fromCols (fromRows (residual A B I) 0) C

def magnitudes {r E : Type} [Fintype r] [DecidableEq r] (M : Matrix r E ℚ) : Set ℚ :=
  {d | d ≠ 0 ∧ ∃ f : r → E, |(M.submatrix id f).det| = d}

/-- The residue sets suffice uniformly for every exterior matrix. -/
def SchurTransfer : Prop :=
  ∀ {X X' Y : Type} {p p' t q : ℕ}
    (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (A' : Matrix (Fin p') X' ℚ) (B' : Matrix (Fin t) X' ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ),
    unitFull A → unitFull A' → records A B = records A' B' →
    magnitudes (block A B C) = magnitudes (block A' B' C)

end GroupOptimization.GeneralDeltaIP.Schur
