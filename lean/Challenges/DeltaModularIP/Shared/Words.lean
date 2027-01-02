module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.GroupConstrainedIP.Lemmas.PackingData
public import Challenges.DeltaModularIP.Shared.PortWalks

/-!
# States, fences, linkages and labels after deletion
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Fence

open GainGraphs SignedGraph
open scoped Classical

variable {V E G : Type} [AddCommGroup G] [Fintype G] {H : SignedGraph V E}

open SignedCycles (State)

/-- Appendix J.1. The two arcs in Section 11.1's double cover. A true bit goes from left
to right. The gain field records the underlying edge for subsequent labellings γ. -/
def cover (H : SignedGraph V E) : GainMultidigraph (State V) (E × Bool) E :=
  SignedCycles.cover H id

/-- Appendix J.1. Every traversal contributes the label of its edge. -/
def label (γ : E → G) (W : Walk (cover H)) := (W.arcs.map (γ ∘ Prod.fst)).sum

/-- Appendix J.1. Deleting vertices removes both states at every deleted vertex. -/
def Survives (W : Walk (cover H)) (X : Set V) := ∀ x ∈ W.verts, x.1 ∉ X

/-- Appendix J.1. Reachability in Γ_H − X includes walks of length zero. -/
def Reaches (H : SignedGraph V E) (X : Set V) (x y : State V) :=
  ∃ W : Walk (cover H), W.start = x ∧ W.finish = y ∧ Survives W X

/-- Appendix J.1. Communication is mutual reachability. -/
def Communicate (H : SignedGraph V E) (X : Set V) (x y : State V) :=
  Reaches H X x y ∧ Reaches H X y x

/-- Appendix J.1. A generating family chooses a self-mate strong component of
Γ_H − X for each permitted X. Its directed cycle labels generate G. -/
def Generating (H : SignedGraph V E) (γ : E → G) (ρ : ℕ)
    (Ω : Finset V → Set (State V)) : Prop :=
  ∀ X, X.card ≤ ρ →
    (∃ x ∈ Ω X, ∀ y, y ∈ Ω X ↔ Communicate H X x y) ∧
    (∀ x, mate x ∈ Ω X ↔ x ∈ Ω X) ∧
    AddSubgroup.closure {z | ∃ C : SimpleCycle (cover H),
      (∀ x ∈ C.toWalk.verts, x ∈ Ω X) ∧ label γ C.toWalk = z} = ⊤

/-- Appendix J.1. A state communicates with all states of the chosen component. -/
def WithComponent (H : SignedGraph V E) (Ω : Finset V → Set (State V))
    (X : Finset V) (x : State V) := ∀ y ∈ Ω X, Communicate H X x y

/-- Appendix J.1. A character takes values in ℝ/ℤ. -/
abbrev Character (G : Type) [AddCommGroup G] := G →+ AddCircle (1 : ℝ)

/-- Appendix J.1. A one-state subgraph Ξ of the double cover uses at most
one state of any vertex. These are the forward states. -/
structure OneState (H : SignedGraph V E) where
  states : Set (State V)
  arcs : Set (E × Bool)
  ends : ∀ a ∈ arcs, (cover H).tail a ∈ states ∧ (cover H).head a ∈ states
  one : Set.InjOn Prod.fst states

/-- Appendix J.1. A potential takes opposite values at mates. -/
def Potential (φ : State V → G) := ∀ x, φ (mate x) = -φ x

/-- Appendix J.1. Use the left-to-right arc to define the shifted edge label.
Lemma J.1 gives the same answer on the other arc. -/
def shift (H : SignedGraph V E) (γ : E → G) (φ : State V → G) (e : E) :=
  γ e - φ ((cover H).head (e, true)) + φ ((cover H).tail (e, true))

end GroupOptimization.DeltaModularIP.Fence

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

open SignedCycles (State)

/-- Section K.1. The set S* of mates of the states of S. -/
def mates (S : Set (State V)) : Set (State V) := mate '' S

/-- Section K.1. A mate-free set has at most one state over each vertex. -/
def MateFree (S : Set (State V)) : Prop := Set.InjOn Prod.fst S

/-- Section K.1. Two sets of states are disjoint over H if their projections are disjoint. -/
def DisjointOver (S T : Set (State V)) : Prop := Disjoint (Prod.fst '' S) (Prod.fst '' T)

/-- Section K.1. A subgraph of Γ_H can omit arcs as well as states. -/
structure Subgraph (H : SignedGraph V E) where
  states : Set (State V)
  arc : E → State V → State V → Prop
  valid : ∀ {e x y}, arc e x y → x ∈ states ∧ y ∈ states ∧ H.CoverArc e x y

/-- Section K.1. The full double cover Γ_H. -/
def cover (H : SignedGraph V E) : Subgraph H where
  states := Set.univ
  arc := H.CoverArc
  valid h := ⟨Set.mem_univ _, Set.mem_univ _, h⟩

/-- Section K.1. Deleting X from Γ_H deletes both states over every vertex in X. -/
def delete (H : SignedGraph V E) (X : Finset V) : Subgraph H where
  states := {x | x.1 ∉ X}
  arc e x y := x.1 ∉ X ∧ y.1 ∉ X ∧ H.CoverArc e x y
  valid h := h

/-- Section K.1. Taking mates preserves the subgraph and reverses each arc. -/
def Subgraph.MateClosed (Ψ : Subgraph H) : Prop :=
  mates Ψ.states = Ψ.states ∧ ∀ e x y, Ψ.arc e x y ↔ Ψ.arc e (mate y) (mate x)

/-- Lemma K.1. A walk of length m has m edges between m + 1 successive visits.
The incidence conditions below distinguish walks in H from walks in Γ_H. -/
structure Walk (U E : Type) where
  length : ℕ
  vertex : Fin (length + 1) → U
  edge : Fin length → E

/-- Lemma K.1. The initial visit of a walk. -/
def Walk.first (W : Walk U E) := W.vertex 0

/-- Lemma K.1. The final visit of a walk. -/
def Walk.last (W : Walk U E) := W.vertex (Fin.last W.length)

/-- Lemma K.1. Edge i joins visits i and i + 1, with either orientation in H. -/
def Walk.InGraph (W : Walk V E) (H : SignedGraph V E) : Prop :=
  ∀ i, H.Joins (W.edge i) (W.vertex i.castSucc) (W.vertex i.succ)

/-- Lemma K.1. A walk in Ψ uses its states and follows its arcs, also for length zero. -/
def Walk.InCover (W : Walk (State V) E) (Ψ : Subgraph H) : Prop :=
  Set.range W.vertex ⊆ Ψ.states ∧
    ∀ i, Ψ.arc (W.edge i) (W.vertex i.castSucc) (W.vertex i.succ)

/-- Lemma K.1. Projection forgets the sign of each state and keeps every edge traversal. -/
def Walk.project (W : Walk (State V) E) : Walk V E :=
  ⟨W.length, fun i ↦ (W.vertex i).1, W.edge⟩

/-- Lemma K.1. Product of edge signs along a walk, counting every occurrence. -/
def Walk.sign (W : Walk V E) (H : SignedGraph V E) : ℤˣ := ∏ i, H.σ (W.edge i)

/-- Section K.1. Paths of a subgraph of Γ_H visit distinct states. -/
structure Path (Ψ : Subgraph H) extends Walk (State V) E where
  inside : toWalk.InCover Ψ
  simple : Function.Injective vertex

variable {Ψ : Subgraph H}

/-- Section K.1. The states of a path. -/
def Path.states (P : Path Ψ) := Set.range P.vertex

/-- Section K.1. The vertices of H under a path. -/
def Path.vertices (P : Path Ψ) := Prod.fst '' P.states

/-- Section K.1. The path traverses the specified arc from x to y. -/
def Path.Uses (P : Path Ψ) (e : E) (x y : State V) : Prop :=
  ∃ i : Fin P.length, P.edge i = e ∧ P.vertex i.castSucc = x ∧ P.vertex i.succ = y

/-- Section K.1. A linkage of order n consists of n state-disjoint paths from S to T.
A one-state path is allowed when its state belongs to both sets. -/
def Linkage (P : Fin n → Path Ψ) (S T : Set (State V)) : Prop :=
  (∀ i, (P i).first ∈ S ∧ (P i).last ∈ T) ∧
    Pairwise fun i j ↦ Disjoint (P i).states (P j).states

/-- Section K.1. In a finite family, count each pair of a path index and a visit over v.
Two visits to opposite states over v count twice. -/
def CongestionAtMost {ι : Type} [Finite ι] (P : ι → Path Ψ) (c : ℕ) : Prop :=
  ∀ v : V, {p : Σ i, Fin ((P i).length + 1) | ((P p.1).vertex p.2).1 = v}.ncard ≤ c

/-- Sections H.1 and K.1. The intersection is a nonempty path common to the row and
column, including the same arcs between consecutive common states. -/
def Crossing (P Q : Path Ψ) : Prop :=
  ∃ R : Path Ψ, R.states = P.states ∩ Q.states ∧
    ∀ e x y, R.Uses e x y → P.Uses e x y ∧ Q.Uses e x y

/-- Sections H.1 and K.1. Every visit to S precedes every visit to T along P. -/
def Path.Before (P : Path Ψ) (S T : Set (State V)) : Prop :=
  ∀ i j, P.vertex i ∈ S → P.vertex j ∈ T → i < j

/-- Sections H.1 and K.1. An (a,b)-fence has 2a rows and b columns. Row index 0
is the first row of the paper and runs from left to right. Columns may extend beyond
the first and last crossings. -/
structure Fence (Ψ : Subgraph H) (a b : ℕ) where
  positive : 0 < a ∧ 0 < b
  row : Fin (2 * a) → Path Ψ
  col : Fin b → Path Ψ
  rows : Pairwise fun i j ↦ Disjoint (row i).states (row j).states
  cols : Pairwise fun i j ↦ Disjoint (col i).states (col j).states
  crossings : ∀ i j, Crossing (row i) (col j)
  down : ∀ j i i', i < i' → (col j).Before (row i).states (row i').states
  across : ∀ i j j', j < j' →
    if Even i.val then (row i).Before (col j).states (col j').states
    else (row i).Before (col j').states (col j).states

/-- Section K.1. The union of the rows and columns is a mate-free subgraph. -/
def Fence.MateFree (F : Fence Ψ a b) : Prop :=
  Words.MateFree ((⋃ i, (F.row i).states) ∪ ⋃ j, (F.col j).states)

/-- Section K.1. A head goes from a marked state to the first state, a tail from the
last state to a marked state. Their two congestions are bounded separately in Γ_H. -/
def Anchored (A : Finset V) (P : Fin n → Path Ψ) (c : ℕ) : Prop :=
  ∃ heads tails : Fin n → Path (cover H),
    (∀ i, (heads i).first.1 ∈ A ∧ (heads i).last = (P i).first ∧
      (tails i).first = (P i).last ∧ (tails i).last.1 ∈ A) ∧
    CongestionAtMost heads c ∧ CongestionAtMost tails c

/-- Section K.1. A fence in a mate-free subgraph of Ψ with an anchoring in Γ_H. -/
def HasAnchoredFence (Ψ : Subgraph H) (A : Finset V) (a b c : ℕ) : Prop :=
  ∃ F : Fence Ψ a b, F.MateFree ∧ Anchored A F.col c

/-- Lemma K.1. A directed cycle visits each of its states once in cyclic order.
The two arcs of an edge of H can both occur on a general directed cycle. -/
structure DirectedCycle (H : SignedGraph V E) where
  length : ℕ
  positive : 0 < length
  state : Fin length ↪ State V
  edge : Fin length → E
  follows : ∀ i, H.CoverArc (edge i) (state i) (state (SignedGraph.next i))

/-- Lemma K.1. The states visited by a directed cycle. -/
def DirectedCycle.states (C : DirectedCycle H) := Set.range C.state

/-- Lemma K.1. The cycle label sums arc labels with multiplicity. -/
def DirectedCycle.label [AddCommGroup G] (C : DirectedCycle H) (γ : E → G) : G :=
  ∑ i, γ (C.edge i)

/-- Lemmas K.1 and K.9(v). The projected edge set is a word with the cycle label. -/
def DirectedCycle.WordWithLabel [AddCommGroup G] (C : DirectedCycle H) (γ : E → G) : Prop :=
  let F := Finset.univ.image C.edge
  H.Word F ∧ (∑ e ∈ F, γ e) = C.label γ

/-- Lemma K.1. The projected cycle has precisely these vertices and edges in order,
and its edge set is a word of the same label. -/
def DirectedCycle.ProjectsToWord [AddCommGroup G] (C : DirectedCycle H) (γ : E → G) : Prop :=
  ∃ D : H.Cycle, List.ofFn D.vertex = List.ofFn (fun i ↦ (C.state i).1) ∧
    List.ofFn D.edge = List.ofFn C.edge ∧ C.WordWithLabel γ

/-! ## K.2–K.3. Marks, losses and rounding -/

/-- Section K.2. States communicate when each can reach the other in Ψ. -/
def Communicate (Ψ : Subgraph H) (x y : State V) : Prop :=
  let reaches := fun u v ↦ ∃ W : Walk (State V) E, W.InCover Ψ ∧ W.first = u ∧ W.last = v
  reaches x y ∧ reaches y x

/-! ## K.8. Mate orbits of strong components -/

/-- Section K.8. A strong component is the communication class of one of its states. -/
def StrongComponent (Ψ : Subgraph H) (Ω : Set (State V)) : Prop :=
  ∃ x ∈ Ω, Ω = {y | Communicate Ψ x y}

/-- Section K.8. A mate orbit is a pair of strong components, a singleton in the
self-mate case. -/
def orbit (Ω : Set (State V)) : Set (Set (State V)) := {Ω, mates Ω}

/-- Lemma K.9. The distinct mate orbits of the components left after deleting X. -/
def orbits [Fintype V] (H : SignedGraph V E) (X : Finset V) : Finset (Set (Set (State V))) :=
  (orbit '' {Ω | StrongComponent (delete H X) Ω}).toFinset

/-- Section K.8. The vertices of H_O are the vertices under the states in O. -/
def orbitVertices (O : Set (Set (State V))) : Set V := Prod.fst '' ⋃₀ O

/-- Section K.8. H_O keeps exactly the edges with an arc inside a component of O.
All edges retain their end signs. -/
def orbitEdges (H : SignedGraph V E) (O : Set (Set (State V))) : Set E :=
  {e | ∃ Ω ∈ O, ∃ x ∈ Ω, ∃ y ∈ Ω, H.CoverArc e x y}

/-- Lemmas K.9–K.11. Deletion of Y keeps precisely the edges with both ends outside Y. -/
def surviving (H : SignedGraph V E) (Y : Finset V) : Set E :=
  {e | H.left e ∉ Y ∧ H.right e ∉ Y}

/-- Section 13 and Lemma K.9. With edges restricted to D, 𝓢 consists of zero and
the labels of words. Isolated vertices do not affect either label set. -/
def 𝓢 [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) (D : Set E) : Set G :=
  {g | g = 0 ∨ ∃ F : Finset E, (F : Set E) ⊆ D ∧ H.Word F ∧ ∑ e ∈ F, γ e = g}

/-- Section 13 and Lemma K.9. With edges restricted to D, 𝓗 is generated by the
labels of directed cycles of the double cover. -/
def 𝓗 [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) (D : Set E) : AddSubgroup G :=
  AddSubgroup.closure {g | ∃ C : DirectedCycle H, Set.range C.edge ⊆ D ∧ C.label γ = g}

end GroupOptimization.DeltaModularIP.Words
