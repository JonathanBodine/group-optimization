import GeneralDeltaChallenges.StripEdges

/-! # Disjoint connections and vertex separators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

def crosses (a b : E → V) (A B S : Set V) :=
  whole a b S ∧ meets A S ∧ meets B S

def paths (a b : E → V) (A B : Set V) (P : Set (Set V)) :=
  P.Pairwise Disjoint ∧ ∀ S ∈ P, crosses a b A B S

structure Barrier (a b : E → V) (A B D K : Set V) : Prop where
  side : A ⊆ D ∪ K
  far : Disjoint D B
  apart : Disjoint D K
  stop : ∀ u ∈ D, ∀ v, Adj a b Set.univ u v → v ∈ D ∪ K

def Alternatives : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (A B : Set V) (m : ℕ),
    (∃ P, paths a b A B P ∧ P.ncard = m) ∨ (∃ D K, Barrier a b A B D K ∧ K.ncard < m)

def Hit : Prop :=
  ∀ {E V : Type} (a b : E → V) (A B D K : Set V), Barrier a b A B D K →
    ∀ S, crosses a b A B S → meets K S

def Capacity : Prop :=
  ∀ {V : Type} [Fintype V] (K : Set V) (P : Set (Set V)), P.Pairwise Disjoint →
    (∀ S ∈ P, meets K S) → P.ncard ≤ K.ncard

def Saturate : Prop :=
  ∀ {V : Type} [Fintype V] (K : Set V) (P : Set (Set V)), P.Pairwise Disjoint →
    (∀ S ∈ P, meets K S) → K.ncard ≤ P.ncard →
    ∃ f : K ≃ P, ∀ i, K ∩ (f i).val = {i.val}

def Exact : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (A B : Set V),
    ∃ D K P, Barrier a b A B D K ∧ paths a b A B P ∧ K.ncard = P.ncard

end GroupOptimization.GeneralDeltaIP.Linkage
