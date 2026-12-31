import GeneralDeltaChallenges.WallGraphLink

/-! # Paths and branch sets in a graph with specified available edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

def Adj (a b : M → V) (X : Set M) (u v : V) :=
  ∃ e ∈ X, join a b e u v

def Tied (a b : M → V) (X : Set M) (A : Set V) :=
  ∀ w : Bits V, (∀ u ∈ A, ∀ v ∈ A, Adj a b X u v → w u = w v) →
    ∀ u ∈ A, ∀ v ∈ A, w u = w v

def Walk (a b : M → V) (X : Set M) {n : ℕ} (p : Fin (n+1) → V) :=
  Injective p ∧ ∀ i : Fin n, Adj a b X (p i.castSucc) (p i.succ)

def Travel : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V), Tied a b X S →
    ∀ x ∈ S, ∀ y ∈ S, ∃ (n : ℕ) (p : Fin (n+1) → V),
      Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = y ∧ Set.range p ⊆ S

def Trace : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (n : ℕ) (p : Fin (n+1) → V),
    Walk a b X p → ∀ i j : Fin (n+1), i ≤ j →
      Tied a b X (p '' Set.Icc i j)

def Fan (a b : M → V) (X : Set M) (S : Set V) (p : E → V)
    (o : V) (A : E → Set V) :=
  o ∈ S ∧ (∀ i, A i ⊆ S ∧ o ∈ A i ∧ p i ∈ A i ∧ Tied a b X (A i)) ∧
    ∀ i j, i ≠ j → ∀ v ∈ A i, v ∈ A j → v = o

def Fork : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V) (p : Fin 3 → V),
    Tied a b X S → (∀ i, p i ∈ S) → ∃ o A, Fan a b X S p o A

def Arms : Prop :=
  ∀ {M V E : Type} [Fintype E] (a b : M → V) (X : Set M) (S : Set V) (p : E → V),
    Tied a b X S → S.Nonempty → (∀ i, p i ∈ S) → Nat.card E ≤ 3 → ∃ o A, Fan a b X S p o A

end GroupOptimization.GeneralDeltaIP.WallGraph
