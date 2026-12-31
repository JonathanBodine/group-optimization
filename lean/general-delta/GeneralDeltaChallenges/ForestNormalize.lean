import GeneralDeltaChallenges.ForestGrowth
import GeneralDeltaChallenges.ForestReference

/-! # Tree coordinates for an actual signed matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def live (T : Tree V) := {v | v ∈ T.P v}

def Valid (T : Tree V) :=
  (∀ v, v ∉ live T → T.P v = ∅) ∧
    ∀ v ∈ live T, T.ht (T.up v) < T.ht v

def incidence (T : Tree V) (a z : E → V) (x y : E → ℚ) (e : E) (t : V) : ℚ :=
  if t ∈ live T then (if t = a e then x e else 0) + (if t = z e then y e else 0) else 0

def chart (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ) (e : E) :=
  column T r (a e) (z e) (x e) (y e)

def Normalize : Prop :=
  ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ),
    Valid T → (∀ i, polarity (r i)) →
      rows (chart T a z r x y) = rows (incidence T a z x y)

structure Basis (T : Tree V) (a z : E → V) where
  atEdge : live T → E
  steps : ∀ t, adjacent a z (atEdge t) t (T.up t)

def Identity (T : Tree V) (a z : E → V) (P : Basis T a z)
    (r : V → ℚ) (x y : E → ℚ) :=
  ∀ t : live T, chart T a z r x y (P.atEdge t) = Pi.single t.val 1

def Switch : Prop :=
  ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
    (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
    ∃ r x' y', (∀ i, polarity (r i)) ∧ (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
      Identity T a z P r x' y' ∧
      rows (incidence T a z x' y') = rows (incidence T a z x y)

def PivotRank : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (T : Tree V) (a z : E → V) (P : Basis T a z)
    (r : V → ℚ) (x y : E → ℚ), Identity T a z P r x y →
    finrank ℚ (project (rows (chart T a z r x y)) (Set.range P.atEdge)) =
      finrank ℚ (rows (chart T a z r x y))

end GroupOptimization.GeneralDeltaIP.ForestLift
