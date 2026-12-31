import GeneralDeltaChallenges.StarAtlas

/-! # Terminals and regions on rooted forest paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

/-- Index each tree edge by its lower vertex. Roots carry the empty path. -/
structure Tree (V : Type) where
  P : V → Set V
  up : V → V
  ht : V → ℕ
  active : ∀ {u t}, t ∈ P u → t ∈ P t
  nested : ∀ {u t}, t ∈ P u → P t ⊆ P u
  depth : ∀ {u t}, t ∈ P u → t ≠ u → ht t < ht u
  chain : ∀ {u t s}, t ∈ P u → s ∈ P u → ht t ≤ ht s → t ∈ P s
  prev : ∀ t, P (up t) = P t \ {t}

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

namespace Tree

def arm (T : Tree V) (x y : V) := T.P x \ T.P y
def path (T : Tree V) (x y : V) := T.arm x y ∪ T.arm y x
def between (T : Tree V) (x y z : V) := T.path x z ⊆ T.path x y
def same (T : Tree V) (f : V → V) (x y : V) :=
  ∀ i ∈ T.path x y, ∀ j ∈ T.path x y, f i = f j

def blocks (T : Tree V) (H : Finset V) (S : Set V) :=
  S = ∅ ∨ (∃ t ∈ S, t ∈ H ∧ ∀ s ∈ S, T.ht s ≤ T.ht t) ∧
           (∃ t ∈ S, T.up t ∈ H ∧ ∀ s ∈ S, T.ht t ≤ T.ht s)

def avoid (T : Tree V) (H : Finset V) (D : Set V) (x y : V) :=
  ∃ z ∈ H, T.between x y z ∧ Disjoint (T.path x z) D

def anchors (T : Tree V) (H : Finset V) (A : Set V) :=
  A = ∅ ∨ ∃ t ∈ H, A = T.P t

structure Regions (T : Tree V) (H : Finset V) (f : V → V) : Prop where
  whole : ∀ x y, (∀ z ∈ H, ¬ T.between x y z) → T.same f x y
  shorter : ∀ x y z, z ∈ H → T.between x y z →
    ∃ w ∈ H, T.between x z w ∧ T.same f x w
  rooted : ∀ x, ∃ A, T.anchors H A ∧ A ⊆ T.P x ∧
    (∀ t ∈ H, t ∈ T.P x → t ∈ A) ∧
    (∀ i ∈ T.P x \ A, f i ∈ T.P x \ A) ∧
    (∀ i ∈ T.P x \ A, ∀ j ∈ T.P x \ A, f i = f j)

end Tree

def Regions : Prop :=
  ∀ {V : Type} [Fintype V] (T : Tree V) (H : Finset V),
    (∃ z ∈ H, T.P z = ∅) → ∃ f, T.Regions H f

def Avoid : Prop :=
  ∀ {V : Type} (T : Tree V) (H : Finset V) (D : Set V) (x y : V),
    T.blocks H (T.arm x y ∩ D) → T.blocks H (T.arm y x ∩ D) →
    (∀ z ∈ H, ¬ T.between x y z) ∧ Disjoint (T.path x y) D ∨ T.avoid H D x y

end GroupOptimization.GeneralDeltaIP.ForestLift
