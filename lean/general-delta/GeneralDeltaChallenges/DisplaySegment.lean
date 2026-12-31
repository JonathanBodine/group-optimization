import GeneralDeltaChallenges.DisplayOrient
import GeneralDeltaChallenges.RegularFromCap
import GeneralDeltaChallenges.Replication

/-! # Explicit presentations of the two smaller spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def segment {K : Type} [Field K] (U : Submodule K (Fin n → K))
    (X : Finset (Fin n)) (p : Bool) :=
  Replication.copies (slice U (↑X) p) (X.orderIsoOfFin rfl)

def SegmentScore : Prop :=
  ∀ {n : ℕ} (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool),
    score (segment L X p) (segment W X p) = score (slice L (↑X) p) (slice W (↑X) p) ∧
    (exactSide (segment L X p) (segment W X p) ↔ exactSide (slice L (↑X) p) (slice W (↑X) p))

def RationalSegment : Prop :=
  ∀ (p : Bool) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ OddPivot.input (H i)) → SP E (fun i ↦ .mask (X i)) →
    ∃ (d : Ω → ℕ) (B : ∀ i, Matrix (Fin (d i)) (Fin (X i).card) ℤ),
      SP E (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) p

def BinarySegment : Prop :=
  ∀ (p : Bool) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (X i)) →
    ∃ B : ∀ i, RecoverRegular.Mat (X i).card,
      SP E (fun i ↦ SignTable.source (B i)) ∧
      ∀ i, BinaryCode.space (B i) = segment (BinaryCode.space (A i)) (X i) p

end GroupOptimization.GeneralDeltaIP.DisplayTree
