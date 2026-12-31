import GeneralDeltaChallenges.SceneryMask

/-! # The exterior remaining beyond a vertex separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag LinkedTest

structure Far (G : Scene E V) (S : Set E) (D : Set V) (q : N → V) (u : F → E) : Prop where
  roots : Injective q
  miss : ∀ i, q i ∉ D
  border : G.rim ⊆ D ∪ Set.range q
  outer : ∀ i, u i ∈ G.graph \ S →
    G.a (u i) ∈ D ∪ Set.range q ∧ G.b (u i) ∈ D ∪ Set.range q

def Near (G : Scene E V) (D : Set V) (v : L → E) :=
  ∀ i, v i ∈ G.graph ∧ G.a (v i) ∉ D ∧ G.b (v i) ∉ D

def exposed (G : Scene E V) (S : Set E) (q : N → V) (u : F → E) :=
  view G (G.graph \ S) u q

def Separator : Prop :=
  ∀ {E V M N F L : Type} (G : Scene E V) (S : Set E) (D : Set V)
    (p : M → V) (q : N → V) (u : F → E) (v : L → E),
    Far G S D q u → Near G D v → (∀ i, v i ∉ S) → (∀ i, p i ∉ D) →
      retain (Sum.elim u v) (shore G S p) =
        series (exposed G S q u) (edgeSide (G.a ∘ v) (G.b ∘ v) (Sum.elim q p) Set.univ)

def Test : Prop :=
  ∀ {E V N F I : Type} [Fintype E] [Fintype F] [Fintype I]
    (G : Scene E V) (S : Set E) (D : Set V) (q : N → V) (u : F → E) (i : I → E),
    Far G S D q u → Near G D i →
      graphTest (exposed G S q u) (G.a ∘ i) (G.b ∘ i) q (nonregularity (total G))

end GroupOptimization.GeneralDeltaIP.Scenery
