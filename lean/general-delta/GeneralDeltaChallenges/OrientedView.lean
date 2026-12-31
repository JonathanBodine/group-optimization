import GeneralDeltaChallenges.RolesSides

/-! # Reading ordered samples in either direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def view (G : Series X) (b : Bool) :=
  if b then G.pair.map Prod.swap else G.pair

def Marginal : Prop :=
  ∀ {X : Type} (G : Series X) (b : Bool) {p : X → Prop},
    ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in view G b, p z.1) ∧
    ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in view G b, p z.2)

def Reverse : Prop :=
  ∀ {X : Type} (G : Series X) (b : Bool) {p : X × X → Prop},
    (∀ᶠ z in view G (!b), p z) ↔ ∀ᶠ z : X × X in view G b, p z.swap

def Realize : Prop :=
  ∀ {X : Type} (G : Series X) (b : Bool) {p : X × X → Prop},
    (∀ᶠ z in view G b, p z) → many p

def Watch : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ b (i j : Role A) a, ∀ᶠ z : X × X in view A.G b,
      reading (Roles.extend (A.world z.1)) (i.idx z.1) (j.idx z.2) a = seen P i j b ∧
      reading (Roles.extend (A.world z.2)) (i.idx z.2) (j.idx z.1) a = seen P i j (!b)

end GroupOptimization.GeneralDeltaIP.Oriented
