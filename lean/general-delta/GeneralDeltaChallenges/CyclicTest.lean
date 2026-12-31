import GeneralDeltaChallenges.CyclicRead

/-! # Bounded samples detecting high cost on a cyclic table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def SelectEdit : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f g : J → Bits I) (p : L → I)
    (r : ℕ), Laminar.edit f g Set.univ r → Laminar.edit (select f p) (select g p) Set.univ r

def KeepTriples : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (t : ℕ),
    Laminar.forbidden f t →
    ∃ C : Set I, C.ncard ≤ 3*t ∧ ∀ {L : Type} [Fintype L] (p : L → I),
      C ⊆ Set.range p → Laminar.forbidden (select f p) t

def LaminarWitness : Prop :=
  ∀ k : ℕ, ∃ b w : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (f : J → Bits I), ¬laminarCost f Set.univ b →
    ∃ C : Set I, C.ncard ≤ w ∧ ∀ {L : Type} [Fintype L] (p : L → I),
      C ⊆ Set.range p → ¬laminarCost (select f p) Set.univ k

def SmallTest : Prop :=
  ∀ k : ℕ, ∃ b w : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
    (f : J → Bits (Fin (n+1))), ¬good f b →
    ∃ C : Set (Fin (n+1)), C.ncard ≤ w ∧
      ∀ {m : ℕ} (p : Fin (m+1) ↪o Fin (n+1)), C ⊆ Set.range p → ¬good (select f p) k

def SampleSparse : Prop :=
  ∀ k : ℕ, ∃ w : ℕ, ∀ {m n : ℕ}, w ≤ m+1 → m ≤ n →
    ∀ {J : Type} [Fintype J] (f : J → Bits (Fin (n+1))),
    (∀ p : Fin (m+1) ↪o Fin (n+1), changesAt (select f p) k) → changesAt f k

def SampleBoth : Prop :=
  ∀ k : ℕ, ∃ b w : ℕ, ∀ {m n : ℕ}, w ≤ m+1 → m ≤ n →
    ∀ {J : Type} [Fintype J] (f : J → Bits (Fin (n+1))),
    (∀ p : Fin (m+1) ↪o Fin (n+1), good (select f p) k) → good f b

end GroupOptimization.GeneralDeltaIP.CyclicTest
