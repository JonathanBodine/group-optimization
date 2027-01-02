module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.GroupConstrainedIP.TreeEncoding
public import Challenges.DeltaModularIP.SignedGraphs

/-!
# Signed sum trees, bag models and separator traces
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Function GroupSFM.Machine
open scoped Classical

variable {E : Type} {n k : ℕ}

section Trees

variable {b l : ℕ}

/-- Theorem 6.4 (Signed sum trees). The two copies of a separator are indexed by false at the
parent and true at the child of the underlying rooted tree. -/
def endpoint (T : Assembly.Rooted b l) (j : Fin l) (s : Bool) : Fin b :=
  if s then T.child j else T.parent j

/-- Theorem 6.4 (Signed sum trees) and Corollary 6.5 (Sides of a sum tree). A bag matroid is
given by its binary cycle space. The bijection between real and virtual labels and local
occurrences enforces unique placement of each real element, disjoint copies and the prescribed
matching of copies. -/
structure SumTree (E : Type) (b l : ℕ) where
  tree : Assembly.Rooted b l
  cols : Fin b → ℕ
  cycles : ∀ u, BinarySpace (Fin (cols u))
  size : Fin l → ℕ
  arity : ∀ j, size j = 0 ∨ size j = 1 ∨ size j = 3
  real : E → Σ u, Fin (cols u)
  copy : ∀ j s, Fin (size j) → Fin (cols (endpoint tree j s))
  placement : Bijective (Sum.elim real (fun z : Σ j, Bool × Fin (size j) ↦
    ⟨endpoint tree z.1 z.2.1, copy z.1 z.2.1 z.2.2⟩))

namespace SumTree

variable (T : SumTree E b l)

/-- Corollary 6.5 (Sides of a sum tree). The child side is the branch below j and the parent side
its complement. -/
def subtree (j : Fin l) (s : Bool) : Set (Fin b) :=
  if s then ↑(T.tree.branch j) else (↑(T.tree.branch j) : Set (Fin b))ᶜ

/-- Corollary 6.5 (Sides of a sum tree). Real elements belonging to one of the two subtrees. -/
def shore (j : Fin l) (s : Bool) : Set E :=
  {e | (T.real e).1 ∈ T.subtree j s}

/-- Theorem 6.4 (Signed sum trees) and Corollary 6.5 (Sides of a sum tree). Read the raw values on
one separator copy in matching order. On a triangle, `SignedSumTree.edgeTrace` takes their cyclic
differences in Section 17.1. -/
def trace {R : Type} (y : ∀ u, Fin (T.cols u) → R) (j : Fin l) (s : Bool) :
    Fin (T.size j) → R :=
  y (endpoint T.tree j s) ∘ T.copy j s

/-- Corollary 6.5 (Sides of a sum tree). In a subtree B match only its internal edges. Only the
real coordinates of B constrain x. -/
def MatchedOn (B : Set (Fin b)) (x : E → ZMod 2) (y : ∀ u, Fin (T.cols u) → ZMod 2) : Prop :=
  (∀ u ∈ B, y u ∈ T.cycles u) ∧
  (∀ e, (T.real e).1 ∈ B → y (T.real e).1 (T.real e).2 = x e) ∧
  ∀ j, T.tree.parent j ∈ B → T.tree.child j ∈ B → T.trace y j false = T.trace y j true

/-- Theorem 6.4 (Signed sum trees) and Corollary 6.5 (Sides of a sum tree). The matched families
give exactly the cycles of M. -/
def Represents (M : BinarySpace E) : Prop :=
  ∀ x, x ∈ M ↔ ∃ y, T.MatchedOn Set.univ x y

/-- Corollary 6.5 (Sides of a sum tree). Read a side on its real elements and its newly exposed
separator. The values of x off this shore are ignored. -/
def SideCycle (j : Fin l) (s : Bool) (x : E → ZMod 2) (d : Fin (T.size j) → ZMod 2) : Prop :=
  ∃ y, T.MatchedOn (T.subtree j s) x y ∧ T.trace y j s = d

/-- Corollary 6.5 (Sides of a sum tree). Only a triangle supports the line of constant
separator cycles. -/
def separatorLine (j : Fin l) : BinarySpace (Fin (T.size j)) :=
  if T.size j = 3 then Submodule.span (ZMod 2) {1} else ⊥

/-- Theorem 6.4 (Signed sum trees) and Corollary 6.5 (Sides of a sum tree). Full projection
excludes a cocircuit in the copy. Its supported cycles exclude a loop at a singleton and make each
triple a triangle. -/
def ValidCopies : Prop :=
  ∀ j s, let K := T.cycles (endpoint T.tree j s)
         let f := T.copy j s
         (∀ d, ∃ y ∈ K, y ∘ f = d) ∧
         ∀ d, d ∈ T.separatorLine j ↔ ∃ y ∈ K, support y ⊆ Set.range f ∧ y ∘ f = d

/-- Theorem 6.4 (Signed sum trees). Each proper sum has enough real elements on both sides. -/
def Proper : Prop :=
  T.ValidCopies ∧ ∀ j s, T.size j + 1 ≤ (T.shore j s).ncard

/-- Theorem 6.4 (Signed sum trees). Local columns of a virtual triangle in bag u. -/
def VirtualTriangle (u : Fin b) (D : Set (Fin (T.cols u))) : Prop :=
  ∃ j s, T.size j = 3 ∧ ∃ h : endpoint T.tree j s = u,
    D = Set.range (fun i ↦ Fin.cast (congrArg T.cols h) (T.copy j s i))

end SumTree

/-- Equation (E.1). Cut edge `j` of a tree with `b` bags and `l` edges. The side row space
is dual to the cycles of the parent (`s = false`) or child (`s = true`) side with its
exposed separator. -/
def SumTree.sideRows {E : Type} [Fintype E] {b l : ℕ} (T : SumTree E b l)
    (j : Fin l) (s : Bool) : BinarySpace (↥(T.shore j s) ⊕ Fin (T.size j)) :=
  dual (Submodule.span (ZMod 2) {w | ∃ x d, T.SideCycle j s x d ∧
    w = Sum.elim (fun e : T.shore j s ↦ x e) d})

/-- Theorem 6.4 (Signed sum trees). A graph is given by its endpoints. An R₁₀ bag lists a five-bit
column for each element, with repeats representing parallel copies. -/
inductive BagModel (c : ℕ) where
  | graphic (v : ℕ) (G : Polyhedra.Digraph v c)
  | cographic (v : ℕ) (G : Polyhedra.Digraph v c)
  | rTen (column : Fin c → Fin 5 → ZMod 2)

/-- Theorem 6.4 (Signed sum trees). A virtual triangle at a cographic bag is the entire star at a
degree-three vertex, directed uniformly inwards or uniformly outwards. -/
def DirectedStar {v c : ℕ} (G : Polyhedra.Digraph v c) (D : Set (Fin c)) : Prop :=
  D.ncard = 3 ∧ ∃ u, D = {a | G.tail a = u ∨ G.head a = u} ∧
    ((∀ a ∈ D, G.tail a = u) ∨ (∀ a ∈ D, G.head a = u))

/-- Theorem 6.4(1) (Signed sum trees) and Lemma B.19 (Star refinement). The integer
kernel consists of the circulations. Net outflow counts tails positively and heads
negatively at each vertex. -/
def BagModel.Circulations {r c v : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (G : Polyhedra.Digraph v c) : Prop :=
  ∀ x, A *ᵥ x = 0 ↔ G.outflow x = 0

/-- Theorem 6.4(2) (Signed sum trees) and Lemma B.19 (Star refinement). Each arc reads the
potential at its head minus the potential at its tail. The integer kernel consists of
these tensions. -/
def BagModel.Tensions {r c v : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (G : Polyhedra.Digraph v c) : Prop :=
  ∀ x, A *ᵥ x = 0 ↔ ∃ φ : Fin v → ℤ, ∀ a, x a = φ (G.head a) - φ (G.tail a)

/-- Theorem 6.4 (Signed sum trees). Check integer circulations or tensions in graph bags. In the
last case the distinct binary columns are exactly the ten weight-three vectors of 𝔽₂⁵, and their
binary dependences are precisely the cycles of the bag. -/
def BagModel.Valid {c r : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (K : BinarySpace (Fin c))
    (triangle : Set (Fin c) → Prop) : BagModel c → Prop
  | .graphic _ G => G.Loopless ∧ BagModel.Circulations A G ∧
      ∀ D, triangle D → StarRefinement.DirectedTriangle G D
  | .cographic _ G => G.Connected ∧ G.Loopless ∧ BagModel.Tensions A G ∧
      ∀ D, triangle D → DirectedStar G D
  | .rTen f => (∀ D, ¬ triangle D) ∧ Set.range f = {v : Fin 5 → ZMod 2 | (support v).ncard = 3} ∧
      ∀ x, x ∈ K ↔ ∑ a, x a • f a = 0

/-- Theorem 6.4 (Signed sum trees). A signed sum tree has a TU presentation and a model in every
bag, and a sign for every matched pair of virtual elements. Validity is checked below. -/
structure SignedSumTree (n b l : ℕ) extends SumTree (Fin n) b l where
  rows : Fin b → ℕ
  A : ∀ u, Matrix (Fin (rows u)) (Fin (cols u)) ℤ
  model : ∀ u, BagModel (cols u)
  sign : ∀ j, Fin (size j) → ℤ

/-- Theorem 6.4 (Signed sum trees). Binary cycles are the kernel of the reduced matrix. -/
def binaryCycles {r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : BinarySpace (Fin n) :=
  LinearMap.ker (A.map (Int.castRingHom (ZMod 2))).mulVecLin

/-- Theorem 6.4 (Signed sum trees), Theorem B.21 (Graphic approximation) and Claim B.Q (Assembly).
Keep edge positions, including parallel arcs. Number
incident vertices in endpoint-list order, retaining one vertex for a nonempty edgeless graph.
Lemma B.19 uses a separate encoding that preserves the supplied graph displays of unprocessed
bags, including isolated vertices. -/
def indexedGraph {v m : ℕ} (tail head : Fin m → Fin v) : Value :=
  let vertices := (List.ofFn tail ++ List.ofFn head).eraseDups
  let ids := fun (a : Fin m → Fin v) ↦ Value.vec m fun i ↦ .idx (vertices.idxOf (a i))
  .pair (.idx (max (min v 1) vertices.length)) (.pair (ids tail) (ids head))

namespace SignedSumTree

variable (S : SignedSumTree n b l)

/-- Theorem 6.4 (Signed sum trees). Signed matching on all separators recovers the integer
kernel exactly. -/
def Recovers (T : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  ∀ x, T *ᵥ x = 0 ↔ ∃ y : ∀ u, Fin (S.cols u) → ℤ,
    (∀ u, S.A u *ᵥ y u = 0) ∧ (∀ e, y (S.real e).1 (S.real e).2 = x e) ∧
    ∀ j i, S.trace y j false i = S.sign j i * S.trace y j true i

/-- Theorem 6.4 (Signed sum trees). The size bounds count bags and all occurrences, including both
copies of every separator. Each separator has a common sign, vacuously so if empty. -/
def Valid (T : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  S.Proper ∧ S.Represents (binaryCycles T) ∧ b ≤ 10 * n ∧ (∑ u, S.cols u) ≤ 61 * n ∧
    (∀ j, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, S.sign j i = ε) ∧ S.Recovers T ∧
    ∀ u, TU (S.A u) ∧ binaryCycles (S.A u) = S.cycles u ∧
      (S.model u).Valid (S.A u) (S.cycles u) (S.VirtualTriangle u)

/-- Theorem 6.4 (Signed sum trees). Tags 0 and 1 designate directed graph models. Tag 2 records
all five bits of every column in the parallel extension of R₁₀. -/
def displayCode (graph : ∀ {v c}, Polyhedra.Digraph v c → Value) {c : ℕ} : BagModel c → Value
  | .graphic _ G => .pair (.idx 0) (graph G)
  | .cographic _ G => .pair (.idx 1) (graph G)
  | .rTen f => .pair (.idx 2) (.vec c fun a ↦ .vec 5 fun i ↦ .bit (decide (f a i ≠ 0)))

/-- Theorem 6.4 (Signed sum trees). The tree, local matrices, bag displays, real locations
and both local positions and sign of each virtual pair. Lengths specify dimensions even
for empty arrays. -/
def pack (display : ∀ {c}, BagModel c → Value) : Value :=
  .pair (.branchEnds S.tree)
    (.pair (.vec b fun u ↦ .pair (.idx (S.cols u))
      (.pair (.integerMatrix (S.A u)) (display (S.model u))))
    (.pair (.vec n fun e ↦ .pair (.idx (S.real e).1.val) (.idx (S.real e).2.val))
      (.vec l fun j ↦ .vec (S.size j) fun i ↦
        .pair (.idx (S.copy j false i).val)
          (.pair (.idx (S.copy j true i).val) (.rat (S.sign j i))))))

/-- Theorem 6.4 (Signed sum trees). The program must produce the indices of the compact graph. -/
def indexedModelCode {c : ℕ} (M : BagModel c) : Value :=
  displayCode (fun G ↦ indexedGraph G.tail G.head) M

/-- Theorem 6.4 (Signed sum trees). Any conversion from the earlier decomposition is part of the
executing program, including the formation of index arrays. -/
def indexedEncode : Value := S.pack indexedModelCode

/-- Lemma 17.1. Varying the rooting gives exactly the whole tree and the two components at every
edge as descendant subtrees. -/
def RootedSubtree (B : Set (Fin b)) : Prop :=
  B = Set.univ ∨ ∃ j s, B = S.subtree j s

/-- Lemma 17.1. There is one trace on every internal edge and also on the edge to the parent, when
present. An empty separator contributes no coordinates. -/
abbrev Coordinates (B : Set (Fin b)) :=
  {e // (S.real e).1 ∈ B} ⊕
    (Σ j : {j // S.tree.parent j ∈ B ∨ S.tree.child j ∈ B}, Fin (S.size j.val))

/-- Lemma 17.1. A singleton trace is its value. On three entries, two forward steps are one
backward step, so we get the previous value minus the current one. -/
def edgeTrace (y : ∀ u, Fin (S.cols u) → ℤ) (j : Fin l) (s : Bool) (i : Fin (S.size j)) : ℤ :=
  let a := S.trace y j s
  if S.size j = 1 then a i else a (SignedGraph.next (SignedGraph.next i)) - a i

/-- Lemma 17.1. Each bag realizes its real values and traces by an integer kernel vector. Store
the trace in the parent convention on internal edges, and in the sole incident bag's convention
on the boundary. -/
def Coupled (B : Set (Fin b)) (x : S.Coordinates B → ℤ) : Prop :=
  ∃ y : ∀ u, Fin (S.cols u) → ℤ, (∀ u ∈ B, S.A u *ᵥ y u = 0) ∧
    (∀ e : {e // (S.real e).1 ∈ B}, y (S.real e).1 (S.real e).2 = x (.inl e)) ∧
    ∀ j : {j // S.tree.parent j ∈ B ∨ S.tree.child j ∈ B}, ∀ i,
      let z := x (.inr ⟨j, i⟩)
      (S.tree.parent j ∈ B → z = S.edgeTrace y j false i) ∧
      (S.tree.child j ∈ B →
        z = (if S.tree.parent j ∈ B then S.sign j i else 1) * S.edgeTrace y j true i)

end SignedSumTree

end Trees

end GroupOptimization.DeltaModularIP
