import GeneralDeltaChallenges.BrickCycles
import GeneralDeltaChallenges.SubdivisionPaths

/-! # Six-edge cycles separated by their vertex colours -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision

structure Hexagons (a z : I → V) (e : J → Fin 6 → I) (v : J → Fin 6 → V)
    (c : J → C) : Prop where
  edges : ∀ j, Injective (e j)
  vertices : ∀ j, Injective (v j)
  around : ∀ j i, (a (e j i) = v j i ∧ z (e j i) = v j (i+1)) ∨
    (a (e j i) = v j (i+1) ∧ z (e j i) = v j i)
  apart : ∀ j l, c j = c l → ∀ i k, v j i = v l k → j = l

def Hex : Prop :=
  ∀ {I J V C : Type} [Fintype I] (a z : I → V) (e : J → Fin 6 → I)
    (v : J → Fin 6 → V) (c : J → C), Hexagons a z e v c →
      Cycles (tension (ZMod 2) a z) (fun j ↦ Set.range (e j)) c

end GroupOptimization.GeneralDeltaIP.Brick
