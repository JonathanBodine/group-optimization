import GeneralDeltaChallenges.Paper6Localization
import GeneralDeltaChallenges.PortFundamental
import GeneralDeltaChallenges.Readings

/-! # Signed private kernels in Theorems 6.1 and 6.3

The catalogue L contains the permitted signed units and signed pairs,
as rows, in arbitrary orientations. It can contain repetitions. A pair
of labels with an edge between them is balanced exactly when the
relative signs agree with that edge. Thus packing is measured by disjoint
vertex sets that admit no consistent choice of signs, including digons. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP Gain.Reading

variable {N t m n h p s : ℕ}

/-- Private rows need only be TU. No restriction on the number of
terminals or on the ranks of their exports is imposed. A primitive
circuit of a TU matrix can equivalently be specified by an elementary
rational vector with one coordinate scaled to 1. -/
structure SignedPresentation (B : Mat ℤ p n) (s : ℕ) where
  h : ℕ
  t : ℕ
  m : ℕ
  rows : Fin p ≃ Fin h ⊕ Fin t
  M : Mat ℤ h n
  P : Mat ℤ t n
  L : Mat ℤ m t
  split : B = (M.fromRows P).submatrix rows id
  full : LinearIndependent ℚ (overQ B).row
  tu : M.IsTotallyUnimodular
  simple : ∀ j, Gain.Reading.Simple (L j)
  packing : Stable.Clause.Packing (Gain.Reading.physical L) s
  coherent : ∀ x, PortSign.atom (PortMinor.dependencies (overQ M)) x →
    (∃ j, x j = 1) → PortMinor.permits (Set.range (overQ L)ᵀ.col) (overQ P *ᵥ x)

/-- The cap upper bound on an input component is independent of any arity
reduction and of whether all pairs of listed terminals are used. -/
def SignedCap : Prop :=
  ∀ {n p s : ℕ} (B : Mat ℤ p n), SignedPresentation B s →
    Cap.AtMost (Cap.rowSpace B) (2^s) ∧
    Cap.AtMost (LinearMap.ker (overQ B).mulVecLin) (2^s)

def CatalogueBound : Prop :=
  ∀ {t m s : ℕ} (L : Mat ℤ m t), (∀ j, Gain.Reading.Simple (L j)) →
    Stable.Clause.Packing (Gain.Reading.physical L) s →
    ∀ I : Fin t → Fin m, Cap.magnitude Lᵀ I ≤ 2^s

/-- A displayed coordinate-sum component of Problem 1.4 in either orientation.
The private presentation is needed only as a promise. Supplying the basis of
the space is the same input convention as Problem 1.4. -/
def SignedPiece (s : ℕ) (C : Piece N) : Prop :=
  LinearIndependent ℚ (overQ C.A).col ∧
  ∃ (p : ℕ) (B : Mat ℤ p N), Nonempty (SignedPresentation B s) ∧
    (Cap.rowSpace C.Aᵀ = Cap.rowSpace B ∨
     Cap.rowSpace C.Aᵀ = LinearMap.ker (overQ B).mulVecLin)

def SignedSumOracle : Prop :=
  ∀ s g : ℕ, 1 ≤ g → ∃ (q : ICode) (d e : ℕ), ∀ J : SumBox,
    J.L.m ≤ g → (∀ i, SignedPiece s (J.P i)) →
    Solves q d e (J.N+J.b) J.input J.Correct

end GroupOptimization.GeneralDeltaIP.Paper.S6
