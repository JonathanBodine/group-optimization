import GeneralDeltaChallenges.LoosePorts

/-! # Appendix K. Communication of marks, column anchoring and nested components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Marks

open GeneralDeltaIP.Flow DirectedPaths Finset BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D : Digraph (State V)}

def Route (f : I → Dart V) (X : Finset V) (x y : State V) : Prop :=
  x.1 ∉ X ∧ Relation.ReflTransGen (fun u v ↦ (directed f).Adj u v ∧ v.1 ∉ X) x y

def Communicate (f : I → Dart V) (X : Finset V) (x y : State V) : Prop :=
  Route f X x y ∧ Route f X y x

def Good (f : I → Dart V) (X : Finset V) (S : Finset (State V)) (v : V) : Prop :=
  v ∉ X ∧ ∀ x : State V, x.1 = v → ∀ y ∈ S, Communicate f X x y

structure Marked [Fintype V] (f : I → Dart V) (L : List (State V)) (A : Finset V)
    (Ω : Finset V → Finset (State V)) (d : ℕ) : Prop where
  path : Trail f univ L
  marks : A ⊆ used L
  card : A.card = d
  exists_state : ∀ X : Finset V, X.card < d → (Ω X).Nonempty
  outside : ∀ X : Finset V, X.card < d → Disjoint (sites (Ω X)) X
  bad : ∀ X : Finset V, X.card < d → (A.filter (fun v ↦ ¬Good f X (Ω X) v)).card ≤ X.card

def Linking : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) L A Ω d, Marked f L A Ω d →
    ∀ S T : Finset (State V), Sheet S → Sheet T → sites S ⊆ A → sites T ⊆ A →
      ∀ m, m ≤ S.card → m ≤ T.card → Joins (directed f) S T m

def Load {J : Type} [Fintype J] (P : J → DirPath D) (c : ℕ) : Prop :=
  ∀ v : V, ∑ j, ((P j).verts.map Prod.fst).count v ≤ c

def Anchor (f : I → Dart V) (A : Finset V) (Q : Linkage D n) (c : ℕ) : Prop :=
  ∃ H T : Fin n → DirPath (directed f), Load H c ∧ Load T c ∧
    ∀ j, (H j).start.1 ∈ A ∧ (H j).finish = (Q.paths j).start ∧
         (T j).start = (Q.paths j).finish ∧ (T j).finish.1 ∈ A

def Separate (Q : Linkage D n) : Prop :=
  Pairwise fun i j ↦ Disjoint (used (Q.paths i).verts) (used (Q.paths j).verts)

def Lost (f : I → Dart V) (X : Finset V) (S : Finset (State V)) (Q : Linkage D n) :=
  univ.filter fun j ↦ ¬ (Disjoint (used (Q.paths j).verts) X ∧
    ∀ y ∈ S, Communicate f X (Q.paths j).start y ∧ Communicate f X (Q.paths j).finish y)

def Losses : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) L A Ω d, Marked f L A Ω d →
    ∀ {D : Digraph (State V)} {n : ℕ} (Q : Linkage D n), D ≤ directed f → Separate Q →
      Anchor f A Q 10 → ∀ X : Finset V, X.card < d → (Lost f X (Ω X) Q).card ≤ 41*X.card

structure Component (f : I → Dart V) (X : Finset V) (S : Finset (State V)) : Prop where
  strong : SimpleIsStronglyConnectedSet (directed f) S
  outside : Disjoint (sites S) X
  maximal : ∀ x ∈ S, ∀ y, Communicate f X x y → y ∈ S

structure Nested (f : I → Dart V) (Ω : Finset V → Finset (State V)) (F : ℕ) : Prop where
  component : ∀ X : Finset V, X.card ≤ 2*F → Component f X (Ω X)
  stable : ∀ X : Finset V, X.card ≤ 2*F → ∀ x ∈ Ω X, mate x ∈ Ω X
  mono : ∀ X Y : Finset V, X ⊆ Y → Y.card ≤ 2*F → Ω Y ⊆ Ω X

def SelectMarks : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) q d F, (lift (Set.range f)).Pack univ q →
    1 ≤ d → 2*(q+1)*d*(d+1) ≤ F → ∀ Ω, Nested f Ω F →
      ∃ L A, Marked f L A Ω d

end GroupOptimization.GeneralDeltaIP.AstraWalks.Marks
