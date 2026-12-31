import GeneralDeltaChallenges.ScaledFace
import GeneralDeltaChallenges.Collective

/-!
# A three-way induction step for small lifts

Pins can simplify the family, reduce the rank after discarding forced
zeros, or leave an interior lifting problem with a support estimate.
The pin bound may depend on the chosen width and residue thresholds.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def RestrictClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ F : Finset (Fin N), Fits P (restrictCols F T)

def LiftChoices (P Q : Family) (a d C : ℕ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ K : ℝ, 0 < K → ∃ c : ℕ, ∀ {N h : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin (a+1)) (Fin N) ℤ),
    Frame T W d → Fits P T → ∀ F : Finset (Fin N), (∃ y, InFace T F d y) →
      (∃ S : Finset (Fin N), S.card ≤ c ∧ Fits Q (restrictCols (F \ S) T)) ∨
      (∃ S : Finset (Fin N), S.card ≤ c ∧ gainRank T W (collective T (F \ S)) ≤ a) ∨
      (ScaledFace T F d C ∧ Wide (sites T W F J) K)

def ClassStep : Prop :=
  ∀ (P Q : Family) (a d C : ℕ), 0 < d → 0 < C → RestrictClosed P →
    ClassSplitting P (a+1) d → ClassLift P a d → ClassLift Q (a+1) d →
    LiftChoices P Q a d C → ClassLift P (a+1) d

def ClassInduction : Prop :=
  ∀ (P Q : Family) (a d : ℕ), 0 < d → RestrictClosed P →
    ClassSplitting P a d → ClassLift Q a d →
    (∀ r, r < a → ∃ C : ℕ, 0 < C ∧ LiftChoices P Q r d C) → ClassLift P a d

end GroupOptimization.GeneralDeltaIP.Gain
