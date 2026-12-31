import GeneralDeltaChallenges.TorsoChosen

/-! # The four corner condition on the retained graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def Uncrossed (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V) :=
  ∀ S ⊆ A, ∀ T ⊆ A, Tied a b H S → Tied a b H T → Disjoint S T →
    ∀ i j k l, i < j → j < k → k < l → p i ∈ S → p j ∈ T → p k ∈ S → p l ∉ T

def Preserve : Prop :=
  ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E)
    (A Z : Set V) (p : Fin n → V), Z ⊆ A → Small a b H A Z →
    Uncrossed a b H A p → Uncrossed Prod.fst Prod.snd (roads a b H A Z) Z p

def ordinary (G : Scene E V) (o : V) := G.graph ∩ insideEdges G.a G.b {o}ᶜ

structure CompassData (G : Scene E V) (o : V) (h : ℕ)
    (W : Drawing G.a G.b (ordinary G o) h) (p : Fin 4 → V) : Prop where
  large : 5 ≤ h
  parity : h%2 = 1
  inside : Set.range W.nodes ⊆ {o}ᶜ
  rim : G.rim = insert o (outline W)
  joint : Tied G.a G.b (ordinary G o) ({o}ᶜ \ outline W)
  corners : ∀ i, endPoint W i (p i)
  distinct : Injective p
  wall : Set.range p ⊆ outline W
  flat : Uncrossed G.a G.b (ordinary G o) {o}ᶜ p

def Obtain : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r : ℕ), Compass.Displayed (@Spokes) U r →
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : Scene E V) (o : V) (h : ℕ)
      (W : Drawing G.a G.b (ordinary G o) h) (p : Fin 4 → V),
      total G = U ∧ r < h ∧ CompassData G o h W p

structure Core (G : Scene E V) (o : V) (p : Fin 4 → V) (Z : Set V) : Prop where
  corners : Set.range p ⊆ Z
  inside : Z ⊆ {o}ᶜ
  small : Small G.a G.b (ordinary G o) {o}ᶜ Z
  four : Four Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) Z (Set.range p)
  flat : Uncrossed Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) Z p

def Extract : Prop :=
  ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
    {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V}, CompassData G o h W p →
    ∃ Z, Core G o p Z

end GroupOptimization.GeneralDeltaIP.Torso
