import GeneralDeltaChallenges.RolesMoving

/-! # Reading from the side facing earlier or later samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def toward (P : Model A) (b : Bool) (i j : Role A) :=
  if b then precedes P j i else precedes P i j

def face (P : Model A) (i : Role A) (b : Bool) :=
  if b then !first P i else first P i

def seen (P : Model A) (i j : Role A) (b : Bool) :=
  if b then P.lower i j else P.upper i j

def consecutive (P : Model A) (b : Bool) (i j : Role A) :=
  aligned P i j ∧ toward P b i j ∧
    ∀ u, aligned P i u → toward P b i u → ¬toward P b u j

def SideOrder : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ b, (∀ i j, toward P b i j ↔ toward P (!b) j i) ∧
      (∀ i, ¬toward P b i i) ∧ (∀ i j k, toward P b i j → toward P b j k → toward P b i k) ∧
      ∀ i j u v, near i u → near j v → (toward P b i j ↔ toward P b u v)

def Directions : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j, aligned P i j → same i j ∨ precedes P i j ∨ precedes P j i

def Readings : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i c, (¬hits P i c → ∀ a b, reading P.inner i c a = seen P i c b) ∧
      (spatial P i c → ∀ b, reading P.inner i c (face P i b) = seen P i c b) ∧
      (hits P i c → ∀ b, toward P b i c → ∀ a, reading P.inner i c a = seen P i c b)

def Nearest : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ b i j, consecutive P b i j → consecutive P (!b) j i ∧
      ∀ u, consecutive P b i u → same j u

def Cancel : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ b i j, consecutive P b i j → ∀ c,
    reading P.inner i c (face P i (!b)) + reading P.inner j c (face P j b) =
      P.lower i c + P.lower j c

def Adjacent : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    Local (outer P) → ∀ b i j, consecutive P b i j →
    consecutive P b (shift i 1) (shift j (-1)) ∨ consecutive P b (shift i 1) (shift j 1)

end GroupOptimization.GeneralDeltaIP.Roles
