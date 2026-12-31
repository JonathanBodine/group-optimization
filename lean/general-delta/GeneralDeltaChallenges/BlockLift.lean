import GeneralDeltaChallenges.Block

/-! # Lifting a low-order cut of a simplified center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Every surviving label gives a nonzero coordinate form, and no two
of those forms agree. -/
def Simple : Prop := Simplifies U Set.univ

def SimpleBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)), Simple B →
    ∀ S : Set ι, Nat.card S < 2 ^ finrank (ZMod 2) (project B S)

/-- The readings in A on the simplified labels determine every reading
on the original set X. -/
def Determines {R : Set ι} (A : Set R) (X : Set ι) : Prop :=
  ∀ x ∈ U, (∀ j ∈ A, x j.val = 0) → ∀ i ∈ X, x i = 0

def Assigns (p : ι → C) {R : Set ι} (A : Set R) : Prop :=
  ∀ c, Determines U A (fiber p c) ∨ Determines U Aᶜ (fiber p c)

def PrivateGain (I X : Set ι) : Prop :=
  Nat.card ↥(X ∩ I) < finrank (ZMod 2) (sectionSpace U X)

def Lift : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I R : Set ι) (A : Set R),
    Pivots B p I → Simplifies (center B I) R → Assigns (center B I) p A →
    let K := project (center B I) R
    cutOrder K A < finrank (ZMod 2) (project K A) →
    cutOrder K A < finrank (ZMod 2) (project K Aᶜ) →
    ∃ X, Whole p X ∧ cutOrder B X ≤ cutOrder K A ∧ PrivateGain B I X ∧ PrivateGain B I Xᶜ ∧
      Determines (center B I) A X ∧ Determines (center B I) Aᶜ Xᶜ

end GroupOptimization.GeneralDeltaIP.Block
