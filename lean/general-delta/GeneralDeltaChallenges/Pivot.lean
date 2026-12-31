import GeneralDeltaChallenges.Reduction
import GeneralDeltaChallenges.Cap

/-!
# A small equation basis from a row pivot

The selector reads coordinates of a row-value vector. Its product with
the constraint matrix is nonsingular. Unlike the saturated construction,
this interface allows a pivot determinant larger than the content.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot

open Polyhedra Matrix GroupSFM.Machine GroupConstrainedIP

structure Data (I : Instance) where
  B : Mat ℤ I.n I.n
  P : Mat ℤ I.n I.m
  H : Mat ℤ (I.m - I.n) I.m

variable {I : Instance}

structure Data.Valid (F : Data I) (Δ : ℕ) : Prop where
  product : F.B = F.P * I.A
  nonsingular : F.B.det ≠ 0
  det_le : F.B.det.natAbs ≤ Δ
  presentation : Cap.Presents F.H I.kernel
  bound : ∀ i j, (F.H i j).natAbs ≤ 2 * Δ
  selected : ∃ r : Fin I.n → Fin I.m, Function.Injective r ∧
    F.P = (1 : Mat ℤ I.m I.m).submatrix r id

def Data.input (F : Data I) : Value :=
  .pair (.integerMatrix F.B) (.pair (.integerMatrix F.P) (.integerMatrix F.H))

/-- The window reduction disposes of zero-column instances before this call. -/
def Construction (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ → 0 < I.n →
    Runs q d e (I.m + I.n) I.input fun out ↦
      ∃ F : Data I, out = F.input ∧ F.Valid Δ

end GroupOptimization.GeneralDeltaIP.Pivot
