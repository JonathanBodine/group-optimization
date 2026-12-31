import GeneralDeltaChallenges.AngularSector

/-! # Disjointness of the connections on a ring -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def Avoid : Prop :=
  ∀ {E V F : Type} {m : ℕ} {a b : E → V} {c d : E → F}
    {q : Fin (m+1) → F} {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F}
    {R C : Set V}, Sector a b c d P q i f →
    Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
    C ⊆ R ∧ ∀ j, i ≠ j → Disjoint C (P j)

def Propagate : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F},
    Sector a b c d P q i f → ∀ {Z : Set E} {A : Set V},
    Tied a b Z A → Disjoint A (P i) → Disjoint A (P (after m i)) →
    (∃ x ∈ A, uniform a b c d x f 0) → ∀ x ∈ A, uniform a b c d x f 0

def Distinct : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ i : Fin (m+1), i ≠ after m i ∧
    ∀ j, i ≠ j → off j i ∨ off j (after m i)

def Separate : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    2 ≤ m → ∀ {P : Fin (m+1) → Set V}, Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
    ∀ {R C D : Set V} {i j : Fin (m+1)} {f g : Bits F}, i ≠ j →
    Sector a b c d P q i f → Sector a b c d P q j g →
    Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
    Bridge a b (cutOut a b c d g R) (P j) (P (after m j)) D →
    Disjoint C D

def Connect : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    2 ≤ m → ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
    ∃ C, Links Q R C

end GroupOptimization.GeneralDeltaIP.Angular
