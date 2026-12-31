import GeneralDeltaChallenges.RolesLines

/-! # Alignment at moving positions and the strict order of their lines -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def aligned (P : Model A) (i j : Role A) := (outer P).jump i = (outer P).jump j

def precedes (P : Model A) (i j : Role A) := before P (.inl i) (.inl j)

def first (P : Model A) (i : Role A) := firstBit P i i

def Hit : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j, (hits P i j ↔ (outer P).jump i j = 1) ∧
      (near i j → (hits P i j ↔ spatial P i j))

def Near : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j, near i j →
      tied P (.inl i) (.inl j) ∧ tied P (.inl i) (.inr j) ∧
      first P i = first P j ∧ (aligned P i j → same i j)

def Classify : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) →
    ∀ i j, (aligned P i j ↔ hits P i (shift j (-1)) ∧ hits P i j) ∧
      (hits P i j ↔ aligned P i j ∨ aligned P i (shift j 1))

def Propagate : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ i j, aligned P i j →
      aligned P (shift i 1) (shift j (-1)) ∨ aligned P (shift i 1) (shift j 1)

end GroupOptimization.GeneralDeltaIP.Roles
