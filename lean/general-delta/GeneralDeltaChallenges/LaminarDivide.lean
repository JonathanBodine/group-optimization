import GeneralDeltaChallenges.LaminarSample

/-! # Refining parts by sampled rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def child (p : Sample f m n) (A : Set I) (z : Bits (Fin m)) :=
  {x ∈ A | x ∉ Set.range p.col ∧ ∀ i, f (p.row i) x = z i}

def divide (p : Sample f m n) (P : Set (Set I)) :=
  {B | ∃ A ∈ P, ∃ z, B = child p A z ∧ B.Nonempty}

def remove (p : Sample f m n) (R : Set J) := R \ Set.range p.row

def initial (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ A ∈ P, compatible f R A

def restricted (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  initial f R P ∧ twice f R P

def Division : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
    (p : Sample f m n) (P : Set (Set I)), parts P →
    parts (divide p P) ∧ (divide p P).ncard ≤ P.ncard * 2^m ∧
    ⋃₀ divide p P = (⋃₀ P) \ Set.range p.col

def Preserve : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
    (p : Sample f m n) (R : Set J) (P : Set (Set I)),
    taken p R P → restricted f R P → restricted f (remove p R) (divide p P)

def refines (f : J → Bits I) (R S : Set J) (P Q : Set (Set I)) :=
  S ⊆ R ∧ ∀ B ∈ Q, (∃ A ∈ P, B ⊆ A) ∧ ∀ i ∈ R \ S, constant (f i) B

def RefineStep : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
    (p : Sample f m n) (R : Set J) (P : Set (Set I)),
    refines f R (remove p R) P (divide p P)

def LaterStep : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
    (p q : Sample f m n) (R S : Set J) (P Q : Set (Set I)),
    taken p R P → refines f (remove p R) S (divide p P) Q → taken q S Q → later p q

end GroupOptimization.GeneralDeltaIP.Laminar
