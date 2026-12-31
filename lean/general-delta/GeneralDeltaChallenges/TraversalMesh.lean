import GeneralDeltaChallenges.TraversalCuts

/-! # Detecting a common component of one color -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def together (a b : E → V) (X : Set E) (u v : V) :=
  ∀ x ∈ resting a b X, x u = x v

def touch (a b : E → V) (X : Set E) (A B : Set V) :=
  ∃ u ∈ A, ∃ v ∈ B, together a b X u v

def whole (a b : E → V) (A : Set V) := Tied a b Set.univ A

def meets (A B : Set V) := (A ∩ B).Nonempty

def carrier (a b : E → V) (X : Set E) (L : Set (Set V)) (D : Set V) :=
  ∃ u, ∀ A ∈ L, Disjoint A D → ∃ v ∈ A, together a b X u v

structure Mesh (a b : E → V) (L P : Set (Set V)) : Prop where
  left : L.Pairwise Disjoint
  right : P.Pairwise Disjoint
  across : ∀ A ∈ L, whole a b A
  along : ∀ B ∈ P, whole a b B
  cross : ∀ A ∈ L, ∀ B ∈ P, meets A B

def CleanTwo : Prop :=
  ∀ {V : Type} [Fintype V] (L : Set (Set V)) (D : Set V), L.Pairwise Disjoint →
    D.ncard + 2 ≤ L.ncard →
    ∃ A ∈ L, ∃ B ∈ L, Disjoint A D ∧ Disjoint B D ∧ A ≠ B

def CompareOn : Prop :=
  ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
    whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
    ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
    ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v

def Shared : Prop :=
  ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C H : Set V),
    X ∪ Y = Set.univ → resolves a b X Y D →
    whole a b A → whole a b B → whole a b C → whole a b H →
    Disjoint C H → Disjoint A D → Disjoint B D → Disjoint C D → Disjoint H D →
    meets A C → meets A H → meets B C → meets B H →
    touch a b X A B ∨ touch a b Y A B

def Pass : Prop :=
  ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C : Set V) (u v : V),
    X ∪ Y = Set.univ → resolves a b X Y D →
    whole a b A → whole a b B → whole a b C → Disjoint A B →
    Disjoint A D → Disjoint B D → Disjoint C D → meets A C → meets B C →
    u ∈ A → v ∈ B → together a b X u v → ∃ z ∈ C, together a b X u z

def EitherSide : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X Y : Set E)
    (D : Set V), Mesh a b L P → X ∪ Y = Set.univ → resolves a b X Y D →
    D.ncard + 2 ≤ L.ncard → D.ncard + 2 ≤ P.ncard →
    carrier a b X L D ∨ carrier a b Y L D

def Opposite : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (L : Set (Set V)) (X Y : Set E)
    (D : Set V), L.Pairwise Disjoint → (∀ A ∈ L, whole a b A) → X ∪ Y = Set.univ →
    resolves a b X Y D → D.ncard + 2 ≤ L.ncard →
    carrier a b X L D → ¬carrier a b Y L D

end GroupOptimization.GeneralDeltaIP.Traversal
