import GeneralDeltaChallenges.WallGraphLink

/-! # Perimeters supported on a wide set of edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def hit (a b : M → V) (A : Set V) (e : M) := a e ∈ A ∨ b e ∈ A

structure Zone (a b : M → V) (X : Set M) (D A P : Set V) : Prop where
  clear : Disjoint A D
  boundary : P ⊆ A
  onDisk : P ⊆ vertices a b X
  exit : ∀ e, hit a b (A \ P) e → a e ∈ A ∪ D ∧ b e ∈ A ∪ D
  tied : ∀ K : Set V, P ⊆ K →
    (∀ e, a e ∈ A → b e ∈ A → (a e ∈ K ↔ b e ∈ K)) → A ⊆ K

def Miss : Prop :=
  ∀ {M V : Type} (a b : M → V) (X B : Set M) (D : Set V)
    (A P : Fin 2 → Set V), (∀ i, Zone a b X D (A i) (P i)) →
    Disjoint (A 0) (A 1) → Linked a b B D →
    (vertices a b X ∩ vertices a b B).Subsingleton →
    ∃ i, Disjoint (A i) (vertices a b B)

def Avoid : Prop :=
  ∀ {M V : Type} (a b : M → V) (X B J : Set M) (D A P : Set V),
    Live (graph a b) → Together (graph a b) Set.univ Set.univ →
    Zone a b X D A P → Separates (graph a b) X B J → Disjoint A (vertices a b B) →
      Disjoint A (vertices a b J)

def Bypass : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (J : Set M) (n w : ℕ)
    (R : Bands (graph a b) J n w) (D : Set V) (A P : Fin 2 → Set V),
    D.ncard * D.ncard < n → (∀ i, Zone a b R.disk D (A i) (P i)) →
    Disjoint (A 0) (A 1) → ∃ i, Disjoint (A i) (vertices a b J)

end GroupOptimization.GeneralDeltaIP.WallGraph
