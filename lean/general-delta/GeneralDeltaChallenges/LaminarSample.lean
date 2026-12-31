import GeneralDeltaChallenges.LaminarForbidden

/-! # Small samples certifying failure of compatible complements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def taken (p : Sample f m n) (R : Set J) (P : Set (Set I)) :=
  (∀ a, p.row a ∈ R) ∧ (∀ b, p.col b ∈ ⋃₀ P) ∧
    ∀ b c, p.part b c → ∃ A ∈ P, p.col b ∈ A ∧ p.col c ∈ A

def FirstSample : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
    (P : Set (Set I)), ¬(∀ A ∈ P, compatible f R A) → ∃ p : Sample f 2 4, taken p R P

def ActiveSet : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R S : Set J)
    (P : Set (Set I)), twice f R P → S ⊆ R → S.ncard ≤ 4 →
    {A ∈ P | ∃ i ∈ S, active f i A}.ncard ≤ 8

def ActiveSample : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
    (P : Set (Set I)), parts P → twice f R P → ¬localFit f R P →
      ∃ p : Sample f 4 128, taken p R P

end GroupOptimization.GeneralDeltaIP.Laminar
