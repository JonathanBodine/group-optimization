import GeneralDeltaChallenges.InterpolationUniform

/-! # Compatibility of splits and independent row complements on parts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def constant (a : Bits I) (A : Set I) := ∀ x ∈ A, ∀ y ∈ A, a x = a y

def active (f : J → Bits I) (i : J) (A : Set I) := ¬ constant (f i) A

def four (f : J → Bits I) (i j : J) (A : Set I) :=
  ∀ a b : ZMod 2, ∃ x ∈ A, f i x = a ∧ f j x = b

def compatible (f : J → Bits I) (R : Set J) (A : Set I) :=
  ∀ i ∈ R, ∀ j ∈ R, ¬ four f i j A

def flips (f g : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ i ∈ R, ∀ A ∈ P, constant (f i - g i) A

def fits (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∃ g, flips f g R P ∧ compatible g R (⋃₀ P)

def localFit (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ S ⊆ R, S.ncard ≤ 4 → fits f S P

def parts (P : Set (Set I)) := P.Pairwise Disjoint

def twice (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ i ∈ R, ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P,
    active f i A → active f i B → active f i C → A = B ∨ A = C ∨ B = C

def group (f : J → Bits I) (R : Set J) (A B : Set I) :=
  {i ∈ R | active f i A ∧ active f i B}

def separated (f : J → Bits I) (A B : Set I) (i j : J) :=
  ¬constant (f i - f j) A ∧ ¬constant (f i - f j) B

def linked (f : J → Bits I) (R : Set J) (A B : Set I) :=
  ∃ u : Fin 3 → J, (∀ a, u a ∈ group f R A B) ∧ Pairwise (fun a b ↦ separated f A B (u a) (u b))

def JointFlips : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A B : Set I),
    Disjoint A B → linked f R A B → localFit f R {A,B} → fits f R {A,B}

def distinguish (f : J → Bits I) (R : Set J) (x y : I) :=
  ∃ i ∈ R, f i x ≠ f i y

def Incident : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
    twice f R P → localFit f R P → ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
    ∀ u : Fin 3 → I, (∀ a, u a ∈ A) →
    Pairwise (fun a b ↦ distinguish f (group f R A B) (u a) (u b)) →
    ¬Pairwise (fun a b ↦ distinguish f (group f R A C) (u a) (u b))

def RootCompatible : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A : Set I),
    compatible f R A → ∃ g, flips f g R {A} ∧
      (∀ i ∈ R, support (g i) ⊆ A) ∧ Interpolation.laminar g R

end GroupOptimization.GeneralDeltaIP.Laminar
