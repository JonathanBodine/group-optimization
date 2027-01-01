import GeneralDeltaChallenges.AstraWalksSigns

/-! # Appendix I. Alternating walks

A port walk records one node of each successive object. For consecutive
entries x and z the transition uses x and the mate of z. The first entry
is an end and the last a leaf. A port cannot occur internally, since that
would require both nodes to be ends.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

def source (i : P) : Node I P := (.inr i,true)
def leaf (i : P) : Node I P := (.inr i,false)

def steps (f : I → Dart V) (p : P → State V) : Digraph (Node I P) where
  Adj x y := ∃ s, spot f p x = some (mate s) ∧ spot f p (mate y) = some s

def fromTo {U : Type} (D : Digraph U) (x y : U) (L : List U) :=
  L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain D.Adj

def portWalk (f : I → Dart V) (p : P → State V) (i j : P) :=
  fromTo (steps f p) (source i) (leaf j)

def route (f : I → Dart V) (p : P → State V) (i j : P) :=
  fromTo (walkGraph f p) (Sum.inl (source i)) (Sum.inl (leaf j))

def reverse (W : List (Place V I P)) := W.reverse.map flip

def expand (f : I → Dart V) (p : P → State V) : List (Node I P) → List (Place V I P)
  | [] => []
  | [x] => [.inl x]
  | x :: y :: L => .inl x :: ((spot f p x).toList.map (fun s ↦ Sum.inr (mate s))) ++
      expand f p (y :: L)

def trace (W : List (Place V I P)) := W.filterMap Sum.getLeft?

def reachable (f : I → Dart V) (p : P → State V) (a : Place V I P) :=
  ∃ i : P, ReflTransGen (walkGraph f p).Adj (.inl (source i)) a

def through (f : I → Dart V) (p : P → State V) (X : Finset V) : I ⊕ P → Prop
  | .inl e => (f e).tail.1 ∈ X ∨ (f e).head.1 ∈ X
  | .inr i => (p i).1 ∈ X

def erase (f : I → Dart V) (p : P → State V) (O : I ⊕ P → Prop) : Digraph (Place V I P) where
  Adj
    | .inl x,.inr s => ¬ O x.1 ∧ spot f p x = some (mate s)
    | .inr s,.inl x => ¬ O x.1 ∧ spot f p (mate x) = some s
    | _,_ => False

def kept (O : I ⊕ P → Prop) : Place V I P → Prop
  | .inl x => ¬ O x.1
  | .inr _ => True

def ArcFacts : Prop :=
  ∀ {V I P : Type} (f : I → Dart V) (p : P → State V),
    (∀ x s, spot f p x = some s → ∀ a, (walkGraph f p).Adj (.inl x) a ↔ a = .inr (mate s)) ∧
    (∀ x a, (walkGraph f p).Adj a (.inl x) ↔ ∃ s, spot f p (mate x) = some s ∧ a = .inr s) ∧
    (∀ (i : P) a, ¬ (walkGraph f p).Adj (.inl (leaf i)) a ∧
      ¬ (walkGraph f p).Adj a (.inl (source i))) ∧
    (∀ a b, (walkGraph f p).Adj a b → (a.isLeft = true ↔ b.isLeft = false)) ∧
    (∀ a b, (walkGraph f p).Adj a b ↔ (walkGraph f p).Adj (flip b) (flip a)) ∧
    (∀ W, List.IsChain (walkGraph f p).Adj W → (reverse W).IsChain (walkGraph f p).Adj) ∧
    (∀ O a b, (erase f p O).Adj a b ↔ (walkGraph f p).Adj a b ∧ kept O a ∧ kept O b) ∧
    ∀ X s, s.1 ∈ X → ∀ a, ¬ (erase f p (through f p X)).Adj a (.inr s) ∧
      ¬ (erase f p (through f p X)).Adj (.inr s) a

def Dictionary : Prop :=
  ∀ {V I P : Type} (f : I → Dart V) (p : P → State V) (i j : P),
    (∀ W, route f p i j W → portWalk f p i j (trace W) ∧ expand f p (trace W) = W ∧
      route f p j i (reverse W)) ∧
    ∀ L, portWalk f p i j L →
      let W := expand f p L
      route f p i j W ∧ trace W = L ∧ expand f p (L.reverse.map mate) = reverse W ∧
      (∀ x, Sum.inl x ∈ W ↔ x ∈ L) ∧
      (∀ s, Sum.inr s ∈ W ↔ ∃ x y, [x,y] <:+: L ∧ spot f p x = some (mate s)) ∧
      (∀ x y, [x,mate y] <:+: L ↔ ∃ s, [.inl x,.inr s,.inl (mate y)] <:+: W) ∧
      ∀ x ∈ L, reachable f p (.inl x) ∧ reachable f p (.inl (mate x))

def Basics : Prop :=
  ArcFacts ∧ Dictionary ∧
    ∀ {V I P : Type} (f : I → Dart V) (p : P → State V) (x : Node I P),
      reachable f p (.inl (mate x)) →
        ∃ j : P, ReflTransGen (walkGraph f p).Adj (.inl x) (.inl (leaf j))

def joins (D : Digraph (Place V I P)) (X Y : Finset (Node I P)) (Q : DirPath D) :=
  ∃ x ∈ X, ∃ y ∈ Y, Q.start = .inl x ∧ Q.finish = .inl y

def NodeMenger : Prop :=
  ∀ {V I P : Type} [Fintype V] [Fintype I] [Fintype P] (f : I → Dart V) (p : P → State V)
    (X Y : Finset (Node I P)) (t : ℕ),
    let D := walkGraph f p
    (∃ Q : Fin t → DirPath D, (∀ i, joins D X Y (Q i)) ∧
      Pairwise fun i j ↦ ∀ x, Sum.inl x ∈ (Q i).verts → Sum.inl x ∉ (Q j).verts) ∨
    ∃ Z : Finset (Node I P), Z.card < t ∧
      ∀ Q, joins D X Y Q → ∃ x ∈ Z, Sum.inl x ∈ Q.verts

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
