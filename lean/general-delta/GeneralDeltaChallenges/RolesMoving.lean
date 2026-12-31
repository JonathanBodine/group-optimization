import GeneralDeltaChallenges.RolesOrder

/-! # Equivalence of positions and comparison after bounded shifts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def Equivalences : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k},
    Equivalence (same (A := A)) ∧ Equivalence (near (A := A)) ∧
    (∀ i j : Role A, same i j → near i j) ∧ ∀ i : Role A, ∀ d, near i (shift i d)

def Moving : Prop :=
  ∀ {X : Type} {h k : ℕ} (A : Study X h k) (f : X → ℤ), moves A.G f →
    (∀ᶠ x in A.G.one, 0 ≤ f x ∧ f x ≤ ((A.world x).n : ℤ)) →
    ∃ i : Role A, i.idx = f

def Translate : Prop :=
  ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
    ∀ i j u v, near i u → near j v →
      ((precedes P i j ↔ precedes P u v) ∧ first P i = first P u ∧ first P j = first P v)

end GroupOptimization.GeneralDeltaIP.Roles
