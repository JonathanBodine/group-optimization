import GeneralDeltaChallenges.TorsoChosen

/-! # Recovering all incidences inside the chosen part of the torso -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def Enumerate : Prop :=
  ∀ {V C : Type} [Fintype V] [Fintype C] (N : C → Set V),
    ∃ (M : Type) (_ : Fintype M) (s : M → C) (l r : M → V), Flaps.Complete N s l r

def Agrees (a b : E → V) (H : Set E) (U : Set V)
    (l r : F → V) (L : Set F) :=
  ∀ x ∈ U, ∀ y, x ≠ y → (Adj a b H x y ↔ Adj l r L x y)

def Agree : Prop :=
  ∀ {E V M : Type} (G : Scene E V) (H : Set E) (A Z U : Set V),
    H ⊆ G.graph → vertices G.a G.b H ⊆ A → U ⊆ Z → Clean G H A Z U →
    let S := chosen G.a G.b H A Z U
    ∀ (s : M → Selected G.a G.b H A Z U) (l r : M → V)
      (F : Scene (Flaps.Out S M) V),
    Flaps.Complete (boundary G.a G.b H A Z U) s l r → Flaps.Replaced G S l r F →
    Agrees F.a F.b F.graph U Prod.fst Prod.snd (roads G.a G.b H A Z)

def Patch : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V] (G : Scene E V) (H : Set E)
    (A Z U : Set V),
    H ⊆ G.graph → vertices G.a G.b H ⊆ A → U ⊆ Z → Small G.a G.b H A Z →
    Clean G H A Z U →
    ∃ (I : Type) (_ : Fintype I) (F : Scene I V), Device.Compression (total G) (total F) ∧
      F.rim = G.rim ∧ Agrees F.a F.b F.graph U Prod.fst Prod.snd (roads G.a G.b H A Z)

end GroupOptimization.GeneralDeltaIP.Torso
