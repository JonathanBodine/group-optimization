import GeneralDeltaChallenges.LaminarTests

/-! # Partitioning each part into regions for its incident links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def tag (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) (A : Set I) (x : I) :=
  insert A {B ∈ P | linked f R A B ∧ ¬special f R K A B x}

def zone (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) (Q : Set (Set I)) :=
  {x | ∃ A ∈ P, x ∈ A ∧ tag f R P K A x = Q}

def sameCode (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (A : Set I) (x y : I) :=
  tag f R P K A x = tag f R P K A y ∧
    (∀ j ∈ U, f j x = f j y) ∧
    ∀ B ∈ P, ∀ z ∈ K ∩ A,
      (distinguish f (group f R A B) x z ↔ distinguish f (group f R A B) y z)

def varies (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (i : J) (A : Set I) (x : I) :=
  x ∈ A ∧ ∃ y ∈ A, sameCode f R U P K A x y ∧ f i x ≠ f i y

def TagShape : Prop :=
  ∀ {I J : Type} (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I),
    testCols f R P K → ∀ A ∈ P, ∀ x ∈ A, ∀ B ∈ tag f R P K A x,
    B ≠ A → tag f R P K A x = {A,B}

def ZoneArray : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
    (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
    localFit f R P → testCols f R P K → ∀ Q : Set (Set I),
    ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ zone f R P K Q) ∧
      ∀ i ∈ R, ∀ A ∈ P, constant (f i - g i) (A ∩ zone f R P K Q)

def OneZone : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
    (P : Set (Set I)) (K : Set I), parts P → localFit f R P → testRows f R P U →
    testCols f R P K → ∀ i ∈ R, ∀ A ∈ P, ∀ x, varies f R U P K i A x →
      ∀ B ∈ P, ∀ y, varies f R U P K i B y → tag f R P K A x = tag f R P K B y

end GroupOptimization.GeneralDeltaIP.Laminar
