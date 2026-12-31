import GeneralDeltaChallenges.ForestPaths

/-! # Rooting a common spanning forest at every vertex of the last deletion set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def adjacent (a z : E → V) (e : E) (x y : V) :=
  (a e = x ∧ z e = y) ∨ (z e = x ∧ a e = y)

def edgeSet (a z : E → V) (U : Set V) :=
  {e | a e ≠ z e ∧ (a e ∈ U ∨ z e ∈ U)}

structure Growth (a z : E → V) (F G : Finset V) where
  U : Set V
  up : V → V
  ht : V → ℕ
  inU : ∀ v ∈ G, v ∈ U
  out : ∀ v ∈ U, v ∉ F
  closed : ∀ e x y, adjacent a z e x y → x ∈ U → y ∉ F → y ∈ U
  zero : ∀ v, (v ∉ U ∨ v ∈ G) → up v = v
  back : ∀ v ∈ U, v ∉ G → up v ∈ U ∧ ht (up v) < ht v ∧ ∃ e, adjacent a z e v (up v)

def Grow : Prop :=
  ∀ {V E : Type} [Fintype V] (a z : E → V) (F G : Finset V), Disjoint F G →
    Nonempty (Growth a z F G)

def Realizes (T : Tree V) (up : V → V) (ht : V → ℕ) :=
  T.up = up ∧ T.ht = ht ∧ (∀ v, v ∈ T.P v ↔ up v ≠ v) ∧
  (∀ v, up v = v → T.P v = ∅)

def Paths : Prop :=
  ∀ {V : Type} (up : V → V) (ht : V → ℕ), (∀ v, up v ≠ v → ht (up v) < ht v) →
    ∃ T : Tree V, Realizes T up ht

end GroupOptimization.GeneralDeltaIP.ForestLift
