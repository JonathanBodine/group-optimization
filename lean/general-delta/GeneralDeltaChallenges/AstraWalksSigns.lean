import GeneralDeltaChallenges.FlowEquality
import GeneralDeltaChallenges.AstraWalksEnds

/-! # Signs and projections in the double cover and the walk digraph

Signs are written additively in ZMod 2, with 0 positive and 1 negative.
An undirected edge can be traversed in either direction. In particular a
physical cycle must use distinct edge indices even when it has length two.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
open GeneralDeltaIP.Flow GainGraphs Finset Trails
open scoped Classical

variable {V I P G : Type} {f : I → Dart V} {p : P → State V} {γ : I → G}
  {X : Finset V} {S : Finset I} {x y : State V} {u v : V} {L : List (I × Bool)}


def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def physical (f : I → Dart V) : GainMultidigraph V (I × Bool) (ZMod 2) where
  tail e := if e.2 then (f e.1).tail.1 else (f e.1).head.1
  head e := if e.2 then (f e.1).head.1 else (f e.1).tail.1
  gain e := bit (f e.1).tail.2 - bit (f e.1).head.2

def Cycle (f : I → Dart V) (L : List (I × Bool)) :=
  (∃ u, Follows (physical f) u L u) ∧ L ≠ [] ∧
    (L.map (physical f).tail).Nodup ∧ (L.map Prod.fst).Nodup

def OddCycle (f : I → Dart V) (L : List (I × Bool)) :=
  Cycle f L ∧ (L.map (physical f).gain).sum ≠ 0

def Closed : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (u : V) L, Follows (physical f) u L u →
    (L.map (physical f).gain).sum ≠ 0 → ∃ C, OddCycle f C ∧ C ⊆ L

def Projection : Prop :=
  Closed ∧ ∀ {V I G : Type} [AddCommGroup G] (f : I → Dart V) (γ : I → G),
    (∀ x L y, Follows (gainLift f γ) x L y → Follows (physical f) x.1 L y.1 ∧
      (L.map (physical f).gain).sum = bit x.2 - bit y.2) ∧
    ∀ C : SimpleCycle (gainLift f γ), Sheet C.verts →
      Cycle f C.arcs ∧ Word f (C.arcs.map Prod.fst).toFinset ∧
        ∑ i ∈ (C.arcs.map Prod.fst).toFinset, γ i = C.gain

abbrev Node (I P : Type) := State (I ⊕ P)
abbrev Place (V I P : Type) := Node I P ⊕ State V

def spot (f : I → Dart V) (p : P → State V) : Node I P → Option (State V)
  | (.inl e,true) => some (f e).tail
  | (.inl e,false) => some (mate (f e).head)
  | (.inr i,true) => some (p i)
  | (.inr _,false) => none

def walkGraph (f : I → Dart V) (p : P → State V) : Digraph (Place V I P) where
  Adj
    | .inl a,.inr x => spot f p a = some (mate x)
    | .inr x,.inl a => spot f p (mate a) = some x
    | _,_ => False

def flip : Place V I P → Place V I P := Sum.map mate mate

def allowed (X : Finset V) : Place V I P → Prop
  | .inl _ => True
  | .inr x => x.1 ∈ X

def undirected (f : I → Dart V) (p : P → State V) (X : Finset V) (a b : Place V I P) :=
  allowed X a ∧ allowed X b ∧ ((walkGraph f p).Adj a b ∨ (walkGraph f p).Adj b a)

def Inside (f : I → Dart V) (X : Finset V) (i : I) :=
  (f i).tail.1 ∈ X ∧ (f i).head.1 ∈ X

def BalancedOn (f : I → Dart V) (X : Finset V) :=
  ¬ ∃ C, OddCycle f C ∧ ∀ e ∈ C, Inside f X e.1

def Unbalanced : Prop :=
  Closed ∧ ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (X : Finset V),
    (BalancedOn f X → ∃ σ, ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head) ∧
    ∀ {P : Type} (p : P → State V) a, Relation.ReflTransGen (undirected f p X) a (flip a) →
      ∃ C, OddCycle f C ∧ ∀ e ∈ C, Inside f X e.1

end GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
