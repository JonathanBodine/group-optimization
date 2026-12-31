import GeneralDeltaChallenges.RegularShoreCode
import GeneralDeltaChallenges.Restore
import GeneralDeltaChallenges.BitPrograms

/-! # Enforcing short binary equations on a regular comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open scoped Classical

/-- Every pattern on at most k labels from the comparison occurs in the input. -/
def Coverage : Prop :=
  ∀ {n : ℕ} (k : ℕ) (U R : Space n), Binary.Covers k U R ↔
    ∀ S : Finset (Fin n), S.card ≤ k → upper R S ≤ upper U S

def CoverageCode : Prop :=
  ∀ (k : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)},
    SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ .bit (decide (Binary.Covers k (space (A i)) (space (B i)))))

/-- A uniform procedure preserving the equations needed for subsequent expansions. -/
def Enforce : Prop :=
  ∀ (h : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)},
    BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ matrix (B i)) →
    (∀ i, close (space (A i)) h (B i)) →
    BitRun src (fun i y ↦ ∃ C : Mat (n i), close (space (A i)) (4*h) C ∧
      Binary.Covers 3 (space (A i)) (space C) ∧ y = matrix C)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
