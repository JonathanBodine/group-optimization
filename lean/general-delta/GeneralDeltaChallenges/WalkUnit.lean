import GeneralDeltaChallenges.WalkLP
import Mathlib.Logic.Relation

/-! # Minimal sets of arcs carrying a unit of flow -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type}

def CanReach (D : Finset (W × W)) (s t : W) : Prop :=
  Relation.ReflTransGen (fun u v ↦ (u,v) ∈ D) s t

def Thin (D : Finset (W × W)) (s t : W) : Prop :=
  CanReach D s t ∧ ∀ e ∈ D, ¬ CanReach (D.erase e) s t

def pulse (D : Finset (W × W)) (u v : W) : ℤ :=
  if (u,v) ∈ D then 1 else 0

def ThinPulse : Prop :=
  ∀ {W : Type} [Fintype W] {D : Finset (W × W)} {s t : W}, Thin D s t →
    ∀ u, ∑ v, (pulse D u v - pulse D v u) =
      (if u = s then 1 else 0) - (if u = t then 1 else 0)

def ThinEnds : Prop :=
  ∀ {W : Type} {D : Finset (W × W)} {s t : W}, Thin D s t →
    ∀ u v, (u,v) ∈ D → CanReach D s u ∧ CanReach D v t

def FlowReach : Prop :=
  ∀ {V : Type} [Fintype V] {f : Node V → Node V → ℤ} {z : V} {k : ℤ},
    Flow f z k → 0 < k →
    CanReach (univ.filter fun e ↦ 0 < f e.1 e.2) (z,false) (z,true)

end GroupOptimization.GeneralDeltaIP.Stable
