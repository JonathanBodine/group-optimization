import GeneralDeltaChallenges.TorsoCore
import GeneralDeltaChallenges.TorsoPatch
import GeneralDeltaChallenges.RingsRoute
import GeneralDeltaChallenges.SceneWidth

/-! # Reducing the two wall configurations to graph data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def GridIn (G : Scene E V) (S : Set E) (k : ℕ) :=
  ∃ R : Grid.Vertex k → Set V, Model G.a G.b (G.graph ∩ S)
    (Interior.left : Grid.Edge k → Grid.Vertex k) Interior.right R

def WideCut (G : Scene E V) (S : Set E) (k : ℕ) :=
  GridIn G S k ∧ GridIn G Sᶜ k

def Levels (G : Scene E V) (N k : ℕ) :=
  ∃ S, WideCut G S k ∧ ∃ n ≥ N, Terrace.Placed (total G) S n

def Disk (a b : E → V) (H : Set E) (U : Set V) (N k : ℕ) :=
  ∀ {I : Type} [Fintype I] (F : Scene I V), Disjoint U F.rim →
    Agrees F.a F.b F.graph U a b H →
    ∃ S, WideCut F S k ∧ Rings.Placed (total F) S N

def Either (G : Scene E V) (o : V) (Z : Set V) (N k : ℕ) :=
  Levels G N k ∨
    ∃ U ⊆ Z, Clean G (ordinary G o) {o}ᶜ Z U ∧
      Disk Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) U N k

def Config : Prop :=
  ∀ N k : ℕ, ∃ r : ℕ, ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
    {G : Scene E V} {o : V} {h : ℕ} {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V},
    r < h → CompassData G o h W p → ∀ Z, Core G o p Z → Either G o Z N k

def Deliver : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
    (G : Scene E V) (o : V) (p : Fin 4 → V) (Z : Set V) (N k : ℕ), Core G o p Z →
    Either G o Z N k →
    ∃ (I : Type) (_ : Fintype I) (F : Scene I V) (S : Set I),
      Device.Compression (total G) (total F) ∧ WideCut F S k ∧
      (Rings.Placed (total F) S N ∨ ∃ n ≥ N, Terrace.Placed (total F) S n)

def Place : Prop := Config → Rings.Configurations
def Distance : Prop := Config → BoundedDistance
def Main : Prop := Config → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Torso
