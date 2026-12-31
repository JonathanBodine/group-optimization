import GeneralDeltaChallenges.Potential

/-! # Signed copies via renaming, signing and one extra coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def SignedClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ s : Fin N → ℤ, (∀ i, |s i| = 1) → Fits P (signedCols T s)

def RenameClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ e : Fin N ≃ Fin N, Fits P (T.submatrix id e)

def DuplicateClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ i : Fin N, Fits P (T.submatrix id (Fin.cons i id))

def CopyStep : Prop :=
  ∀ P : Family, SignedClosed P → RenameClosed P → DuplicateClosed P → CopyClosed P

def PotentialSign : Prop := ∀ q A, SignedClosed (Potential q A)

def PotentialRename : Prop := ∀ q A, RenameClosed (Potential q A)

def PotentialDuplicate : Prop := ∀ q, DuplicateClosed (AnyRadius q)

end GroupOptimization.GeneralDeltaIP.Gain
