import GeneralDeltaChallenges.RolesStudy

/-! # Spatial incidence and local equivalence of moving positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def Lines : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    (∀ i j, spatial P i j ↔ same i j ∨ same i (shift j 1)) ∧
    ∀ i, line P.inner (shift i) (shift i)

def SmallChange : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j, same i j →
      (∀ c, P.upper i c = P.upper j c ∧ P.lower i c = P.lower j c ∧
        ∀ b, reading P.inner i c b = reading P.inner j c b) ∧
      (∀ r, P.upper r i = P.upper r j ∧ P.lower r i = P.lower r j ∧
        ∀ b, reading P.inner r i b = reading P.inner r j b)

def Shifted : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    (∀ i, line (outer P) (shift i) (shift i)) ∧ whole (outer P) ∧ whole (reversed (outer P))

end GroupOptimization.GeneralDeltaIP.Roles
