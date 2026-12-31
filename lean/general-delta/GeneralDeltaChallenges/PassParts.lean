import GeneralDeltaChallenges.Flexible
import GeneralDeltaChallenges.Mixed

/-! # Passing from bounded packings to small lifts, factor by factor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

def Pass (P Q : Gain.Family) (c : ℕ) : Prop :=
  ∃ K : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
    ∃ Z : Finset (Fin N), Z.card ≤ K ∧ Fits Q (restrictCols (univ \ Z) T)

/-- The target can depend on the number of parts in the signed union.
It is reached before the signs of the parts are chosen. -/
structure Admits (P : Gain.Family) : Prop where
  copies : CopyClosed P
  restrict : RestrictClosed P
  transfer : ∀ c : ℕ, ∃ Q : Gain.Family, SignedClosed Q ∧ Pass P Q c ∧
    ∀ a d : ℕ, 0 < d → Flexible Q a d

def either (P Q : Gain.Family) : Gain.Family := fun n X ↦ P n X ∨ Q n X

def PassParallel : Prop :=
  ∀ (P Q A B : Gain.Family) c, Pass P A c → Pass Q B c →
    Pass (Flow.Parallel P Q) (Flow.Parallel A B) c

def Either : Prop := ∀ (P Q : Gain.Family), Admits P → Admits Q → Admits (either P Q)
def Together : Prop := ∀ (P Q : Gain.Family), Admits P → Admits Q → Admits (Flow.Parallel P Q)

def Wings : Prop := ∀ q, Admits (WingFamily q)

def PinParts : Prop := ∀ (P Q : Gain.Family) c, RestrictClosed P → SignedClosed Q →
  Pass P Q c → Pinned P Q c

def Splitting : Prop := ∀ (P : Gain.Family), Admits P →
  ∀ a d : ℕ, 0 < d → ClassSplitting P a d

end GroupOptimization.GeneralDeltaIP.Terrain
