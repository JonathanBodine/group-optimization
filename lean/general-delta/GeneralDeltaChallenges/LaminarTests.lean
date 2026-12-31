import GeneralDeltaChallenges.LaminarSplits

/-! # Bounded tests for shared rows and incident groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def large (f : J → Bits I) (U : Set J) (i : J) (A : Set I) :=
  active f i A ∧ ∀ j ∈ U, ¬constant (f i - f j) A

def special (f : J → Bits I) (R : Set J) (K : Set I) (A B : Set I) (x : I) :=
  ∃ y ∈ K ∩ A, ¬distinguish f (group f R A B) x y

def testRows (f : J → Bits I) (R : Set J) (P : Set (Set I)) (U : Set J) :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ R, large f U i A → large f U i B → linked f R A B

def testCols (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
    ∀ x ∈ A, special f R K A B x ∨ special f R K A C x

def TwoTests : Prop :=
  ∀ {I : Type} [Fintype I] (A : Set I) (d : I → I → Prop), (∀ i j, d i j → d j i) →
    (∀ i ∈ A, ¬d i i) → (¬∃ u : Fin 3 → I, (∀ a, u a ∈ A) ∧ Pairwise (fun a b ↦ d (u a) (u b))) →
    ∃ B ⊆ A, B.ncard ≤ 2 ∧ ∀ x ∈ A, ∃ y ∈ B, ¬d x y

def PickRows : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
    ∃ U : Set J, U.ncard ≤ 2 * P.ncard^2 ∧ testRows f R P U

def PickCols : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
    twice f R P → localFit f R P →
    ∃ K : Set I, K.ncard ≤ 2 * P.ncard^3 ∧ testCols f R P K

end GroupOptimization.GeneralDeltaIP.Laminar
