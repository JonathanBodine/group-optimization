module

public import Challenges.DeltaModularIP.Defs
public import Challenges.DeltaModularIP.Algorithms

/-!
# The promise and output in Theorem A
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupSFM.Machine

variable {X : Type} {n r : ℕ}

/-- Theorem A (Bounded distance to regularity of binary reductions). V is
a coordinate minor of the binary reduction or of its dual. The ambient
space and the choice of minor are promises, never part of the input. -/
def ReductionMinor (D : ℕ) (V : BinarySpace X) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (L : RationalSpace E), μ L ≤ D ∧
    (CoordinateMinor (bin L) V ∨ CoordinateMinor (dual (bin L)) V)

/-- Theorem A (Bounded distance to regularity of binary reductions). A
binary basis is presented in rows. Its row span is V. -/
def binarySpan (A : Matrix (Fin r) (Fin n) (ZMod 2)) : BinarySpace (Fin n) :=
  Submodule.span (ZMod 2) (Set.range A.row)

/-- Theorem A (Bounded distance to regularity of binary reductions). The
column count followed by the rows of bits, also for a zero-row basis. -/
def binaryInput (A : Matrix (Fin r) (Fin n) (ZMod 2)) : Value :=
  .pair (.idx n) (.vec r fun i ↦ .vec n fun j ↦ .bit (decide (A i j ≠ 0)))

/-- Theorem A (Bounded distance to regularity of binary reductions). The output is a full-row-rank
TU matrix on the given coordinates, within distance C after reduction of its rows. -/
def RegularOutput (V : BinarySpace (Fin n)) (C : ℕ) (out : Value) : Prop :=
  ∃ (p : ℕ) (T : Matrix (Fin p) (Fin n) ℤ), TU T ∧ LinearIndependent ℚ (overQ T).row ∧
    dist V (row₂ T) ≤ C ∧ out = .integerMatrix T

/-- Theorem A (Bounded distance to regularity of binary reductions) and Corollary
3.2 (Spaces of bounded μ near TU blocks coupled through a signed graph). One C works
for the distance and recovery. The input has constant register width and r ≤ n by
independence, so these two polynomial bounds give bit time polynomial in n + 1. -/
def RegularBound (D C : ℕ) : Prop :=
  (∀ {X : Type} [Fintype X] (V : BinarySpace X), ReductionMinor D V → dreg V ≤ C) ∧
  ∃ (q : Program) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    LinearIndependent (ZMod 2) A.row → ReductionMinor D (binarySpan A) →
    StrongRun q d e (r + n) (binaryInput A) (RegularOutput (binarySpan A) C)

end GroupOptimization.DeltaModularIP
