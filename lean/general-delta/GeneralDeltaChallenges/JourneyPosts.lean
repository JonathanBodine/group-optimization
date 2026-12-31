import GeneralDeltaChallenges.JourneyOrder
import GeneralDeltaChallenges.Cylinder

/-! # Partitioning ordered paths into radial branch sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Posts {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (R : Fin (h+1) → Set V) (A : Fin (h+1) → I → Set V) : Prop where
  start : ∀ i, p i ∈ A 0 i
  subset : ∀ j i, A j i ⊆ (Q.line i).used
  visits : ∀ j i, R j ∩ (Q.line i).used ⊆ A j i
  live : ∀ j i, (A j i).Nonempty
  tied : ∀ j i, whole a b (A j i)
  apart : ∀ i, Pairwise (fun j k ↦ Disjoint (A j i) (A k i))
  step : ∀ j : Fin h, ∀ i, ∃ x ∈ A j.castSucc i, ∃ y ∈ A j.succ i,
    Adj a b Set.univ x y

def Radial : Prop :=
  ∀ {E V I : Type} {h : ℕ} {a b : E → V} {p : I → V}
    {Y : Set V} (Q : Family a b p Y) (R : Fin (h+1) → Set V),
    (∀ i j, meets (R j) (Q.line i).used) → Proper Q R →
    ∃ A, Posts Q R A

open PairRepair

structure Links {a b : E → V} {p : Fin (d+1) → V} {Y : Set V} (Q : Family a b p Y)
    (R : Set V) (C : Fin (d+1) → Set V) : Prop where
  onRing : ∀ i, C i ⊆ R
  tied : ∀ i, whole a b (C i)
  dis : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  first : ∀ i, meets (Q.line i).used (C i)
  last : ∀ i, ∃ x ∈ C i, ∃ y ∈ R ∩ (Q.line (after d i)).used, Adj a b Set.univ x y
  avoid : ∀ i j, i ≠ j → Disjoint (C i) (Q.line j).used

def Assemble : Prop :=
  ∀ {E V : Type} {h d : ℕ} {a b : E → V} {p : Fin (d+1) → V}
    {Y : Set V} (Q : Family a b p Y) (R : Fin (h+1) → Set V)
    (A C : Fin (h+1) → Fin (d+1) → Set V),
    Posts Q R A → Pairwise (fun j k ↦ Disjoint (R j) (R k)) →
    (∀ j, Links Q (R j) (C j)) →
    ∃ B : Cylinder.Site d h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
      ∀ i, p i ∈ B (Cylinder.contacts h i)

end GroupOptimization.GeneralDeltaIP.Journey
