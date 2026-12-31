import GeneralDeltaChallenges.BlockLift

/-! # Representing the three boundary directions in an order-two block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- On U, a linear form is determined by its shore if it vanishes on
words zero there. U will typically be a cleared center. -/
def Reads (D : Set ι) (g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) : Prop :=
  ∀ x ∈ U, (∀ i ∈ D, x i = 0) → g x = 0

/-- Every nonzero form determined by D occurs among the coordinates in A. -/
def Shows (D A : Set ι) : Prop :=
  ∀ g, Reads U D g → (∃ x ∈ U, g x ≠ 0) → ∃ i ∈ A, ∀ x ∈ U, x i = g x

/-- The pair-sum version is convenient for pivoting. -/
def Sums (D A : Set ι) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, (∃ x ∈ U, x i ≠ x j) →
    ∃ k ∈ A, ∀ x ∈ U, x k = x i + x j

/-- A wing has positive private rank. -/
def Active (D : Set ι) : Prop :=
  3 ≤ Nat.card D ∧ cutOrder U D = 2 ∧ 0 < finrank (ZMod 2) (sectionSpace U D)

/-- Fibers not used as wings are empty or singletons. Larger wings
must expose all their own directions. A triple may use a supplier
anywhere on the cleared center. -/
structure System (P : Set ι → Prop) (p : ι → C) (I : Set ι) : Prop where
  parts : Partition U P 2 p
  pins : Pivots U p I
  wings : ∀ c, let D := fiber p c
               2 ≤ Nat.card D → Active U D ∧ Shows (center U I) D Set.univ ∧
                 (4 ≤ Nat.card D → Shows (center U I) D D)

def PairTest : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D A : Set ι),
    D ⊆ A → finrank (ZMod 2) (project B D) ≤ 2 → (Shows B D A ↔ Sums B D A)

def Majority : Prop :=
  ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
    (p : ι → C) (I R : Set ι), System B P p I → Simplifies (center B I) R →
    ∀ A : Set R, Assigns (center B I) p A

def Exposure : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    ThreeConnected B → Active B D → 4 ≤ Nat.card D →
    ∃ J, J ⊆ D ∧ Private B D J ∧ Shows (center B J) D D

def OrderTwo : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
    ThreeConnected B → Flag.Tangle B 2 P →
    ∃ (p : ι → ι) (I : Set ι), System B P p I ∧
      ∀ R, Simplifies (center B I) R → 4 ≤ Nat.card R →
        InternalFour (project (center B I) R)

def TwoStep : Prop := Exposure → OrderTwo

def CenterTwo : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
    (a : ℕ), ThreeConnected B → Flag.Tangle B 2 P → Flag.InternalTest B a →
    ∃ (p : ι → ι) (I : Set ι), System B P p I ∧ regularDistance (center B I) ≤ max 1 a

end GroupOptimization.GeneralDeltaIP.Wing
