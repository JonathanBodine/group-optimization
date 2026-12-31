import GeneralDeltaChallenges.LaminarRestore

/-! # Running either refinement for boundedly many steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def walk (f : J → Bits I) (R : Set J) (P : Set (Set I)) (m n t : ℕ) :=
  ∃ s : Fin t → Sample f m n, (∀ i, taken (s i) R P) ∧
    ∀ i j, i < j → later (s i) (s j)

structure Stage (f : J → Bits I) (R S : Set J) (P Q : Set (Set I)) (m n t : ℕ) : Prop where
  apart : parts Q
  fine : refines f R S P Q
  size : Q.ncard ≤ P.ncard * (2^m)^t
  rows : (R \ S).ncard ≤ m*t
  cols : ((⋃₀ P) \ (⋃₀ Q)).ncard ≤ n*t

def Advance : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
    (p : Sample f m n) (R : Set J) (P : Set (Set I)) (t : ℕ),
    parts P → taken p R P →
    (walk f (remove p R) (divide p P) m n t → walk f R P m n (t+1)) ∧
    ∀ S Q, Stage f (remove p R) S (divide p P) Q m n t → Stage f R S P Q m n (t+1)

def Run : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (m n : ℕ)
    (ok done : Set J → Set (Set I) → Prop),
    (∀ R P, parts P → ok R P → ¬done R P → ∃ p : Sample f m n,
      taken p R P ∧ ok (remove p R) (divide p P)) →
    ∀ t R P, parts P → ok R P →
    walk f R P m n t ∨ ∃ S Q, Stage f R S P Q m n t ∧ ok S Q ∧ done S Q

def FirstPartition : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ l : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
    ¬forbidden f k → ∃ P, parts P ∧ P.ncard ≤ l ∧ ⋃₀ P = Set.univ ∧ initial f Set.univ P

def TwoParts : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ b : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
    ¬forbidden f k → ∀ A B : Set I, Disjoint A B →
    compatible f Set.univ A → compatible f Set.univ B →
    ∃ h, (∀ i, ∀ x ∉ A ∪ B, h i x = f i x) ∧ compatible h Set.univ (A ∪ B) ∧
      edit f h Set.univ b

end GroupOptimization.GeneralDeltaIP.Laminar
