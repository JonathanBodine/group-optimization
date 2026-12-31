import GeneralDeltaChallenges.JourneyFamily

/-! # Bounding the number of rings straddling a common height -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def same (R : J → Set V) (x y : V) := ∃ i, x ∈ R i ∧ y ∈ R i

structure Nest (a b : E → V) (p : I → V) (Y : Set V) (R : Fin k → Set V) : Prop where
  apart : Pairwise (fun i j ↦ Disjoint (R i) (R j))
  tied : ∀ i, whole a b (R i)
  outer : ∀ i, Disjoint (R i) (Set.range p)
  inner : ∀ i, Disjoint (R i) Y
  through : ∀ i, ∀ A, whole a b A →
    (meets (Set.range p) A ∨ ∃ j < i, meets (R j) A) →
    (meets Y A ∨ ∃ j > i, meets (R j) A) → meets (R i) A

def straddles (R : Set V) (u v : V → ℤ) (z : ℤ) :=
  (∃ x ∈ R, u x < z) ∧ ∃ y ∈ R, z ≤ v y

def Straddle : Prop :=
  ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V} {Y : Set V} {R : Fin k → Set V}
    {Q : Family a b p Y} {u v : V → ℤ},
    Nest a b p Y R → Heights Q (same R) u v →
    ∀ i z, straddles (R i) u v z → ∃ j, ∃ x ∈ (Q.line j).used, x ∈ R i ∧ u x < z ∧ z ≤ v x

def Rising : Prop :=
  ∀ {E V I : Type} {a b : E → V} {p : I → V} {Y : Set V} {Q : Family a b p Y}
    {H : V → V → Prop} {u v : V → ℤ}, Heights Q H u v →
    ∀ i, ∀ j l : Fin ((Q.line i).n+1), j < l → v ((Q.line i).pos j) ≤ u ((Q.line i).pos l)

def Count : Prop :=
  ∀ {E V I : Type} [Fintype I] {k : ℕ} {a b : E → V} {p : I → V}
    {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
    Nest a b p Y R → Heights Q (same R) u v →
    ∀ z, {i | straddles (R i) u v z}.ncard ≤ Fintype.card I

end GroupOptimization.GeneralDeltaIP.Journey
