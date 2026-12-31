import GeneralDeltaChallenges.FlapsPins

/-! # Replacing each piece by exactly one edge per pair of nodes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Complete (N : C → Set V) (s : M → C) (l r : M → V) : Prop where
  ends : ∀ j, l j ∈ N (s j) ∧ r j ∈ N (s j) ∧ l j ≠ r j
  all : ∀ c, ∀ x ∈ N c, ∀ y ∈ N c, x ≠ y →
    ∃ j, s j = c ∧ ({l j,r j} : Set V) = {x,y}
  unique : ∀ i j, s i = s j → ({l i,r i} : Set V) = {l j,r j} → i = j

def links (D : Pieces E C V) (s : M → C) (l r : M → V) (j : M) :=
  pair D (s j) (l j) (r j)

def projected (s : M → C) (l r : M → V) (h : C → Bits V) : Bits M :=
  fun i ↦ h (s i) (l i) + h (s i) (r i)

def Compatible (D : Pieces E C V) (s : M → C) (l r : M → V) (x : Bits E) (y : Bits M) :=
  ∃ h : C → Bits V, physical D h = x ∧ projected s l r h = y

def AllPairs : Prop :=
  ∀ {E C V M : Type} (D : Pieces E C V) (s : M → C) (l r : M → V),
    Joined D → Complete D.nodes s l r → Catalog D.tag (display D) s (links D s l r)

def CompatibleRange : Prop :=
  ∀ {E C V M : Type} (D : Pieces E C V) (s : M → C) (l r : M → V),
    Complete D.nodes s l r → ∀ (x : Bits E) (y : Bits M),
    Compatible D s l r x y ↔
      ∃ v ∈ display D, phys E (Port D) v = x ∧
        LinearMap.pi (links D s l r) (marks E (Port D) v) = y

def Substitute : Prop :=
  ∀ {E C V M : Type} [Fintype C] [Fintype V] (D : Pieces E C V)
    (s : M → C) (l r : M → V), Joined D → Complete D.nodes s l r →
    ∀ (U : Space E) (W : Space M),
    (∀ x, x ∈ U ↔ ∃ y ∈ W, Compatible D s l r x y) →
    (∀ y ∈ W, ∃ x, Compatible D s l r x y) → Compression U W

end GroupOptimization.GeneralDeltaIP.Flaps
