import GeneralDeltaChallenges.CarveRim

/-! # Keeping only the edges incident with the strict interior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

def Forget : Prop :=
  ∀ {E V : Type} [Fintype E] {m : ℕ} {a b : E → V} {H L : Set E}
    {p : Fin m → V}, Faces.Disk a b H p → L ⊆ H → Faces.Disk a b L p

def Relabel : Prop :=
  ∀ {E V I : Type} [Fintype E] [Fintype I] {m : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {l r : I → V} {L : Set I}, Faces.Disk a b H p →
    (∀ i ∈ L, l i = r i ∨ Adj a b H (l i) (r i)) → Faces.Disk l r L p

def Hide : Prop :=
  ∀ {I V : Type} (G : Scenery.Scene I V) (A B : Set V), Disjoint A G.rim →
    Disjoint A B → B.Nonempty →
    fringe G.a G.b G.graph A ⊆ complete G.a G.b G.graph (A ∪ B) →
    ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = B ∧
      K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A

def Restrict : Prop :=
  ∀ {E V F I : Type} [Fintype E] [Fintype I] [Fintype F] [Nonempty F] {m n : ℕ}
    {a b : E → V} {H : Set E} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F} {A U : Set V},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    Disjoint (Set.range p) (Set.range y) → Region a b H y c d t 1 A → A ⊆ U →
    ∀ G : Scenery.Scene I V, Disjoint U G.rim → Torso.Agrees G.a G.b G.graph U a b H →
    ∃ K : Scenery.Scene I V, Scenery.total K = Scenery.total G ∧ K.rim = Set.range y ∧
      K.a = G.a ∧ K.b = G.b ∧ K.graph = fringe G.a G.b G.graph A ∧
      Faces.Disk K.a K.b K.graph y

end GroupOptimization.GeneralDeltaIP.Carve
