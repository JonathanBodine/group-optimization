import GeneralDeltaChallenges.RegularPaths

/-! # Packing odd paths by matching the two states of each vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Function DirectedPaths
open scoped Classical

variable {V U : Type}

/-- Isolated odd parts left after removing the ports X. -/
def Barrier (R : U → U → Prop) (A X : Finset U) (B : Finset (Finset U)) : Prop :=
  X ⊆ A ∧ (∀ S ∈ B, S ⊆ A \ X ∧ Odd S.card ∧
    ∀ x ∈ S, ∀ y ∈ A \ X, R x y → y ∈ S) ∧
    ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T

def MatchBarrier : Prop :=
  ∀ {U : Type} [Fintype U] (R : U → U → Prop), (∀ ⦃x y⦄, R x y → R y x) →
    ∀ (A : Finset U) (d : ℕ), Even (A.card + d) →
    (∃ X ⊆ A, X.card ≤ d ∧ Pairs R (A \ X)) ∨
      ∃ X B, Barrier R A X B ∧ X.card + d < B.card

def exposed (R : Finset (State V)) := R.filter (fun u ↦ mate u ∉ R)

def obstructed [Fintype V] (R Y : Finset (State V)) :=
  (univ \ sites R) ∪ sites (exposed R \ Y)

def Chosen (D : Digraph (State V)) (R Y : Finset (State V)) : Prop :=
  Y ⊆ exposed R ∧
  ∀ x ∈ Y, ∀ z ∈ Y,
    Relation.ReflTransGen (fun a b ↦ Edge D a b ∧ b ∈ R) x z → x = z

def BarrierSize : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S X : Finset (State V))
    (B : Finset (Finset (State V))), Sheet S → Barrier (Edge D) (available S) X B →
    let R := available S \ X
    ∃ Y, Chosen D R Y ∧ (obstructed R Y).card + B.card ≤ S.card + X.card

def BlocksPaths : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S R Y : Finset (State V)),
    Sheet S → R ⊆ available S → Chosen D R Y →
    ∀ L, RegularPath D S L → ¬ Disjoint (used L) (obstructed R Y)

def OddPathPacking : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)),
    Displays f D → ∀ (S : Finset (State V)) (k : ℕ), Sheet S →
    (∃ P : Fin k → List (State V), (∀ i, RegularPath D S (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))) ∨
    ∃ H : Finset V, H.card < 2*k ∧ ∀ L, RegularPath D S L → ¬ Disjoint (used L) H

end GroupOptimization.GeneralDeltaIP.Flow
