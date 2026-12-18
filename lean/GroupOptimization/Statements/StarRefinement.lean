module

public import GroupOptimization.Statements.IntegerTape
public import GroupOptimization.Statements.BinaryMatroids

/-!
# StarRefinement. Non-crossing three-edge cuts and signed star refinement

All graphs are finite. Vertices and local edge occurrences have zero-based indices.
An arc ID denotes one undirected edge for cuts and connectivity, with the displayed
orientation used for signed coordinates. In a tree on `n` physical elements the
labels below `n` are physical. Each higher label in use identifies two distinct
local occurrences, one at each end of a link. The two local signs encode any
signed bijection, including a permutation, by naming matched slots alike.
-/

@[expose] public section

namespace GroupOptimization.StarRefinement

open Set Matrix
open scoped BigOperators

variable {v e n : ℕ}

/-- A loop never crosses a shore. Parallel edge IDs contribute separately. -/
def cut (G : Graph v e) (A : Set (Fin v)) : Set (Fin e) :=
  {i | ¬ (G.tail i ∈ A ↔ G.head i ∈ A)}

def Noncrossing : Prop :=
  ∀ (v e : ℕ) (G : Graph v e),
    (∀ A : Set (Fin v), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cut G A).ncard) →
    ∀ A B, (cut G A).ncard = 3 → (cut G B).ncard = 3 →
      A ∩ B = ∅ ∨ A \ B = ∅ ∨ B \ A = ∅ ∨ (A ∪ B)ᶜ = ∅

structure Bag where
  id : ℕ
  edges : ℕ
  rep : Display edges
  label : Fin edges → ℕ
  neg : Fin edges → Bool

/-- Link IDs distinguish even empty separators. Ordering the keys specifies the
slots at both ends. Reversing the choice of link direction has no effect. -/
structure Link where
  id : ℕ
  left : ℕ
  right : ℕ
  keys : List ℕ

structure SumTree where
  bags : List Bag
  links : List Link

def Bag.labels (b : Bag) : Set ℕ := range b.label
def Link.labels (l : Link) : Set ℕ := {a | a ∈ l.keys}
def Link.incident (l : Link) (a : ℕ) : Prop := a = l.left ∨ a = l.right

def Bag.isCographic (b : Bag) : Bool :=
  match b.rep with | .cographic .. => true | _ => false

def signed {R : Type} [Neg R] (neg : Bool) (a : R) : R := if neg then -a else a

/-- Local coordinates are relative to the common labelled coordinates `x`.
The graphic equation is conservation. The cographic equation uses head minus tail.
For a matrix display, the local vector is the coordinatewise image of an integer
kernel vector. Over ℤ this gives the signed lattice itself. Over `ZMod 2` it
gives its reduction modulo two, and all local signs disappear. -/
def Bag.allows (b : Bag) {R : Type} [CommRing R] (x : ℕ → R) : Prop :=
  let y := fun i ↦ signed (b.neg i) (x (b.label i))
  match b.rep with
  | .graphic _ G => G.incidence.map (fun z ↦ (z : R)) *ᵥ y = 0
  | .cographic v H => ∃ p : Fin v → R, ∀ i, y i = p (H.head i) - p (H.tail i)
  | .matrix _ A => ∃ z : Fin b.edges → ℤ, A *ᵥ z = 0 ∧ ∀ i, (z i : R) = y i

/-- A matrix display presents the signed cycle lattice in its given column order.
One TU witness on the same columns both represents the labelled matroid over ℚ
and has exactly the displayed integer kernel. Its row count may differ. -/
def Bag.represents (b : Bag) (M : Matroid (Fin b.edges)) : Prop :=
  M.E = univ ∧ match b.rep with
  | .graphic _ G => BinaryMatroids.Represents (G.incidence.map (fun z ↦ (z : ℚ))) M
  | .cographic _ H => BinaryMatroids.Represents (H.incidence.map (fun z ↦ (z : ℚ))) M.dual
  | .matrix _ A =>
    ∃ (s : ℕ) (B : Polyhedra.Mat ℤ s b.edges), Polyhedra.TotallyUnimodular B ∧
      BinaryMatroids.Represents (B.map (fun z ↦ (z : ℚ))) M ∧
      ∀ z : Fin b.edges → ℤ, A *ᵥ z = 0 ↔ B *ᵥ z = 0

/-- Reachability on bag IDs, using the chosen links in either direction. -/
def joined (ls : List Link) (a b : ℕ) : Prop :=
  Relation.EqvGen (fun i j ↦ ∃ l ∈ ls, l.left = i ∧ l.right = j) a b

def SumTree.topology (T : SumTree) : Prop :=
  let ids := T.bags.map Bag.id
  ids ≠ [] ∧ ids.Nodup ∧ (T.links.map Link.id).Nodup ∧
  (∀ l ∈ T.links, l.left ∈ ids ∧ l.right ∈ ids ∧
    ¬ joined (T.links.filter fun k ↦ k.id != l.id) l.left l.right) ∧
  ∀ a ∈ ids, ∀ b ∈ ids, joined T.links a b

/-- Physical labels occur exactly once, with their original signs. Link keys are
globally fresh, and occur exactly at their two endpoints. This includes simultaneous
disjointness of all the interfaces at a bag. -/
def SumTree.labelling (T : SumTree) (n : ℕ) : Prop :=
  (∀ b ∈ T.bags, Function.Injective b.label ∧ ∀ i, b.label i < n → b.neg i = false) ∧
  (∀ a : Fin n, ∃! b, b ∈ T.bags ∧ a.val ∈ b.labels) ∧
  (T.links.flatMap Link.keys).Nodup ∧
  (∀ l ∈ T.links, ∀ a ∈ l.keys, n ≤ a) ∧
  ∀ b ∈ T.bags, ∀ a, n ≤ a → (a ∈ b.labels ↔ ∃ l ∈ T.links, l.incident b.id ∧ a ∈ l.keys)

/-- Integer circuit lines on the two copies of a triangle must agree after applying
the signed slot identifications. Coordinates outside the triangle are set to zero. -/
def SameLine (b c : Bag) (l : Link) : Prop :=
  ∀ x : ℕ → ℤ, (∀ a ∉ l.labels, x a = 0) → (b.allows x ↔ c.allows x)

def ProperEnd (b : Bag) (M : Matroid (Fin b.edges)) (l : Link) : Prop :=
  let S := b.label ⁻¹' l.labels
  match l.keys.length with
  | 0 => 0 < b.edges
  | 1 => 3 ≤ b.edges ∧ ∀ i ∈ S, ¬ M.IsLoop i ∧ ¬ M.IsColoop i
  | 3 => 7 ≤ b.edges ∧ M.IsCircuit S ∧ ∀ D ⊆ S, ¬ M.IsCocircuit D
  | _ => False

def SumTree.proper (T : SumTree) (n : ℕ) : Prop :=
  T.topology ∧ T.labelling n ∧
  (∀ b ∈ T.bags, ∃ M, b.represents M ∧ ∀ l ∈ T.links, l.incident b.id → ProperEnd b M l) ∧
  ∀ l ∈ T.links, l.keys.length = 3 → ∀ b ∈ T.bags, b.id = l.left →
    ∀ c ∈ T.bags, c.id = l.right → SameLine b c l

/-- Gluing matches the common signed slots exactly and projects out *all* virtual
labels. The two-element field version uses binary characteristic vectors of cycle supports. -/
def SumTree.glued (T : SumTree) {R : Type} [CommRing R] (z : Fin n → R) : Prop :=
  ∃ x : ℕ → R, (∀ i, x i.val = z i) ∧ ∀ b ∈ T.bags, b.allows x

/-- Delete a link and take the component at its left end. Choosing the component
away from any fixed root gives the usual nested-or-disjoint physical subtrees. -/
def SumTree.leftShore (T : SumTree) (l : Link) (n : ℕ) : Set (Fin n) :=
  {i | ∃ b ∈ T.bags, i.val ∈ b.labels ∧
    joined (T.links.filter fun k ↦ k.id != l.id) l.left b.id}

open scoped Classical in
/-- Physical labels below a link when the tree is rooted at the specified bag ID. -/
noncomputable def SumTree.below (T : SumTree) (root : ℕ) (l : Link) (n : ℕ) : Set (Fin n) :=
  if joined (T.links.filter fun k ↦ k.id != l.id) l.left root
  then (T.leftShore l n)ᶜ else T.leftShore l n

def SumTree.laminar (T : SumTree) (n : ℕ) : Prop :=
  ∀ root ∈ T.bags, ∀ l ∈ T.links, ∀ k ∈ T.links,
    let X := T.below root.id l n
    let Y := T.below root.id k n
    X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y

open scoped Classical in
def SumTree.decomposes (T : SumTree) {r : ℕ} (A : Polyhedra.Mat ℤ r n) (M : Matroid (Fin n)) :
    Prop :=
  T.proper n ∧ T.laminar n ∧
  (∀ z : Fin n → ℤ, T.glued z ↔ A *ᵥ z = 0) ∧
  ∀ C : Set (Fin n), T.glued (fun i ↦ if i ∈ C then (1 : ZMod 2) else 0) ↔ BinaryMatroids.IsCycle M C

/-- One nonloop representative per parallel class, restricted to its original label.
Loops of the cographic matroid (graph bridges) contribute no representative. -/
def GoodSimplification (M : Matroid (Fin e)) : Prop :=
  ∃ S ⊆ M.E, 4 ≤ S.ncard ∧ BinaryMatroids.KConnected 3 (M.restrict S) ∧
    (∀ i ∈ S, ¬ M.IsLoop i) ∧ ∀ i ∈ M.E, ¬ M.IsLoop i →
      ∃! j, j ∈ S ∧ (i = j ∨ M.IsCircuit {i, j})

def SumTree.marked (T : SumTree) (b : Bag) : Prop :=
  b.isCographic ∧ ∃ l ∈ T.links, l.incident b.id ∧ l.keys.length = 3

def Loopless (G : Graph v e) : Prop := ∀ i, G.tail i ≠ G.head i

def SumTree.inputPromise (T : SumTree) : Prop :=
  ∀ b ∈ T.bags, T.marked b → ∃ (v : ℕ) (H : Graph v b.edges), b.rep = .cographic v H ∧
    H.Connected ∧ Loopless H ∧ ∃ M, b.represents M ∧ GoodSimplification M

/-- A link between two cographic bags contributes twice. -/
def SumTree.triangleIncidences (T : SumTree) : ℕ :=
  ((T.bags.filter Bag.isCographic).map fun b ↦ T.links.countP fun l ↦
    l.keys.length == 3 && (b.id == l.left || b.id == l.right)).sum

def SumTree.occurrences (T : SumTree) : ℕ := (T.bags.map Bag.edges).sum

/-- A degree-three all-in or all-out star. The three other endpoints are distinct. -/
def CoherentStar (G : Graph v e) (S : Set (Fin e)) : Prop :=
  S.ncard = 3 ∧ ∃ c, S = {i | G.tail i = c ∨ G.head i = c} ∧
    ((∀ i ∈ S, G.tail i = c ∧ G.head i ≠ c) ∧ InjOn G.head S ∨
     (∀ i ∈ S, G.head i = c ∧ G.tail i ≠ c) ∧ InjOn G.tail S)

/-- Every unmarked input bag survives with its ID, ordered occurrences, signs and
display. This includes all original graphic and parallel-R10 representations. -/
def StarOutput (T U : SumTree) : Prop :=
  (∀ b ∈ T.bags, ¬ T.marked b → b ∈ U.bags) ∧
  ∀ b ∈ U.bags, match b.rep with
  | .cographic _ H => ∀ l ∈ U.links, l.incident b.id → l.keys.length = 3 →
      H.Connected ∧ Loopless H ∧ CoherentStar H (b.label ⁻¹' l.labels)
  | .graphic _ G => b ∉ T.bags → Loopless G ∧
      ∀ l ∈ U.links, l.incident b.id → l.keys.length = 3 →
        DirectedTriangle G (b.label ⁻¹' l.labels)
  | .matrix .. => b ∈ T.bags

/-! ## Signed local replacements -/

def patchLabels (bs : List Bag) : Set ℕ := {a | ∃ b ∈ bs, a ∈ b.labels}
def linkLabels (ls : List Link) : Set ℕ := {a | ∃ l ∈ ls, a ∈ l.labels}

/-- Allowed values on the boundary of a patch, after matching and eliminating its
internal slots. This definition also keeps old singleton and triangle slots exposed
at the boundary, even when their global link goes to a different bag. -/
def patchTrace {R : Type} [CommRing R] (bs : List Bag) (boundary : Set ℕ) (x : ℕ → R) : Prop :=
  ∃ y : ℕ → R, EqOn y x boundary ∧ ∀ b ∈ bs, b.allows y

/-- A surviving end outside a replacement keeps its bag. An incident end can be
reattached anywhere in the replacement that carries all its keys. -/
def reroutes (old new : List Bag) (l k : Link) : Prop :=
  let endAt := fun a b ↦ if a ∈ old.map Bag.id then b ∈ new.map Bag.id else b = a
  k.id = l.id ∧ k.keys = l.keys ∧ endAt l.left k.left ∧ endAt l.right k.right

/-- Replace a connected part of a labelled tree. Only the indicated internal links
are removed or inserted. Local orientation changes are allowed only when the exposed
signed trace is preserved, including every physical coordinate. Intermediate bare
six-element K4 caps need only satisfy the tree and labelling conditions. -/
def Patch (n : ℕ) (T U : SumTree) (old new : List Bag) (removed added : List Link) : Prop :=
  U.topology ∧ U.labelling n ∧
  (∃ kept, T.bags.Perm (old ++ kept) ∧ U.bags.Perm (new ++ kept)) ∧
  (∃ ls ks, T.links.Perm (removed ++ ls) ∧ U.links.Perm (added ++ ks) ∧
    List.Forall₂ (reroutes old new) ls ks) ∧
  let boundary := patchLabels old \ linkLabels removed
  boundary = patchLabels new \ linkLabels added ∧
  (∀ x : ℕ → ℤ, patchTrace old boundary x ↔ patchTrace new boundary x) ∧
  (∀ x : ℕ → ZMod 2, patchTrace old boundary x ↔ patchTrace new boundary x)

/-- Two arcs have the same unordered endpoints. -/
def sameEnds {V : Type} (a b c d : V) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def SimpleGraphDisplay (G : Graph v e) : Prop :=
  Loopless G ∧ ∀ i j, sameEnds (G.tail i) (G.head i) (G.tail j) (G.head j) → i = j

/-- A core has one edge per nonzero parallel class of cographic columns. A missing
class denotes a free (zero-column) coordinate. Its list sums use signs relative
to the common labels, so each occurrence in a class retains its own sign. -/
structure Core (b : Bag) where
  verts : ℕ
  edges : ℕ
  graph : Graph verts edges
  cls : Fin b.edges → Option (Fin edges)
  neg : Fin b.edges → Bool

def Core.models {b : Bag} (K : Core b) : Prop :=
  b.isCographic ∧ 4 ≤ K.verts ∧ SimpleGraphDisplay K.graph ∧
  (∀ D : Set (Fin K.verts), D.ncard ≤ 2 → ∀ u ∉ D, ∀ w ∉ D,
    K.graph.joined {i | K.graph.tail i ∉ D ∧ K.graph.head i ∉ D} u w) ∧
  (∀ j, ∃ i, K.cls i = some j) ∧
  (∃ M, b.represents M ∧ (∀ i, K.cls i = none ↔ M.IsLoop i) ∧
    ∀ i j, K.cls i ≠ none → (K.cls i = K.cls j ↔ i = j ∨ M.IsCircuit {i, j})) ∧
  ∀ x : ℕ → ℤ, b.allows x ↔ ∃ p : Fin K.verts → ℤ, ∀ j,
    (∑ i, if K.cls i = some j then signed (K.neg i) (x (b.label i)) else 0) =
      p (K.graph.head j) - p (K.graph.tail j)

def Core.projection {b : Bag} (K : Core b) (S : Set ℕ) : Set (Fin K.edges) :=
  {j | ∃ i, b.label i ∈ S ∧ K.cls i = some j}

/-- Contract the complement of the shore to one cap vertex, dropping precisely
the edges internal to that complement. Edge IDs of the child lift injectively.
Surviving labels keep their parent classes, including the free class. The fresh
link supplies one occurrence on each of the three cap edges. -/
def Capped {b c : Bag} (K : Core b) (A : Set (Fin K.verts)) (L : Core c) (fresh : Link) :
    Prop :=
  L.models ∧ ∃ (q : Fin K.verts → Fin L.verts) (liftEdge : Fin L.edges ↪ Fin K.edges),
    Function.Surjective q ∧ (∀ u w, q u = q w ↔ u = w ∨ (u ∉ A ∧ w ∉ A)) ∧
    range liftEdge = {j | K.graph.tail j ∈ A ∨ K.graph.head j ∈ A} ∧
    (∀ i, sameEnds (L.graph.tail i) (L.graph.head i)
      (q (K.graph.tail (liftEdge i))) (q (K.graph.head (liftEdge i)))) ∧
    (∀ i j, b.label i = c.label j → (L.cls j).map liftEdge = K.cls i) ∧
    liftEdge '' (L.projection fresh.labels) = cut K.graph A

/-- One uncancelled arm of the raw split consists of a capped cographic bag and
the fresh three-slot link joining it to the middle. -/
structure Arm where
  bag : Bag
  link : Link

def Arm.caps {b : Bag} (a : Arm) (K : Core b) (shore : Set (Fin K.verts)) (mid : Bag) : Prop :=
  a.link.keys.length = 3 ∧ sameEnds a.link.left a.link.right a.bag.id mid.id ∧
  ∃ L : Core a.bag, Capped K shore L a.link

/-- A raw middle has three cyclically oriented bundles. Each layer picks one edge
of each bundle and their union uses every occurrence. Layers are the old triangles
on the chosen projection and one new triple per arm. -/
def Middle (m : Bag) (layers : Set Link) : Prop :=
  ∃ (v : ℕ) (G : Graph v m.edges), m.rep = .graphic v G ∧ ∃ f : Fin 3 ≃ Fin v,
    (∀ i, ∃ j, G.tail i = f j ∧ G.head i = f (j + 1)) ∧
    (∀ l ∈ layers, DirectedTriangle G (m.label ⁻¹' l.labels)) ∧
    m.labels = {a | ∃ l ∈ layers, a ∈ l.labels}

/-- A two-arm split caps both nonsingleton shores of a three-edge bond. A one-arm
split extracts all repeated copies of a singleton star and retains its complementary
shore with one fresh star at the cap. Unrelated triples remain whole by labelling. -/
def Split (n : ℕ) (T U : SumTree) : Prop :=
  ∃ (b m : Bag) (arms : List Arm) (K : Core b) (A : Set (Fin K.verts)),
    K.models ∧ (cut K.graph A).ncard = 3 ∧
    let selected : Set Link := {l | l ∈ T.links ∧ l.incident b.id ∧ l.keys.length = 3 ∧
      K.projection l.labels = cut K.graph A}
    selected.Nonempty ∧
    ((2 ≤ A.ncard ∧ 2 ≤ Aᶜ.ncard ∧ ∃ a d, arms = [a, d] ∧
      a.caps K A m ∧ d.caps K Aᶜ m) ∨
     (A.ncard = 1 ∧ (∃ l ∈ selected, ∃ k ∈ selected, l.id ≠ k.id) ∧
      ∃ d, arms = [d] ∧ d.caps K Aᶜ m)) ∧
    Middle m (selected ∪ {l | l ∈ arms.map Arm.link}) ∧
    Patch n T U [b] (m :: arms.map Arm.bag) [] (arms.map Arm.link)

/-- Bare K4 cographic cap. The fresh link is the entire incident star at a vertex. -/
def BareK4 (b : Bag) (l : Link) : Prop :=
  ∃ (v : ℕ) (H : Graph v b.edges), b.rep = .cographic v H ∧ v = 4 ∧ b.edges = 6 ∧
    SimpleGraphDisplay H ∧ CoherentStar H (b.label ⁻¹' l.labels)

/-- Spoke replacement at an absorbed triangle layer. Its three vertices survive
and receive one spoke each, carrying the three remaining K4 labels. Every other
arc of the middle keeps its endpoints and direction. Patch traces fix spoke signs. -/
def SpokeReplacement (m b out : Bag) (l : Link) : Prop :=
  ∃ (v w : ℕ) (G : Graph v m.edges) (H : Graph w out.edges),
    m.rep = .graphic v G ∧ out.rep = .graphic w H ∧ DirectedTriangle G (m.label ⁻¹' l.labels) ∧
    ∃ (f : Fin v ↪ Fin w) (c : Fin w), c ∉ range f ∧ insert c (range f) = univ ∧
      (∀ i, m.label i ∉ l.labels → ∃ j, out.label j = m.label i ∧
        H.tail j = f (G.tail i) ∧ H.head j = f (G.head i)) ∧
      (∀ i, m.label i ∈ l.labels → ∃ j, out.label j ∈ b.labels \ l.labels ∧
        sameEnds (H.tail j) (H.head j) c (f (G.tail i)))

/-- Only a fresh triangle link can be absorbed. The fused bag is graphic. -/
def Absorb (n : ℕ) (original T U : SumTree) : Prop :=
  ∃ b m out l, l.id ∉ original.links.map Link.id ∧ l.keys.length = 3 ∧
    sameEnds l.left l.right b.id m.id ∧ BareK4 b l ∧ SpokeReplacement m b out l ∧
    Patch n T U [b, m] [out] [l] []

/-- Change a cographic graph display in place, including ordering and orienting the
labels on subdivisions and attaching free coordinates. A display change has one bag
on each side, the same exposed labels, and no new or removed link. -/
def Redisplay (n : ℕ) (T U : SumTree) : Prop :=
  ∃ b c, T.marked b ∧ c.isCographic ∧ Patch n T U [b] [c] [] []

/-! ## Explicit algorithm and bounds -/

/-- Input order is list order for bags, links and slots, and `Fin` order for local
occurrences and rows. Bag ID and edge count precede the labels and local sign bits.
The display tag is 0 for graphic, 1 for cographic and 2 for a signed matrix.
A graph payload gives its vertex count, tails and heads. A matrix payload gives its
row count and all entries in row-major order. -/
def Bag.encode (b : Bag) : List ℚ :=
  let graphData := fun {v : ℕ} (tag : ℚ) (G : Graph v b.edges) ↦
    [tag, (v : ℚ)] ++ IntegerTape.idArray G.tail ++ IntegerTape.idArray G.head
  let data := match b.rep with
    | .graphic _ G => graphData 0 G
    | .cographic _ H => graphData 1 H
    | .matrix r A => [2, (r : ℚ)] ++ RationalSolve.rowMajor (A.map (fun z ↦ (z : ℚ)))
  [(b.id : ℚ), (b.edges : ℚ)] ++ List.ofFn (fun i ↦ (b.label i : ℚ)) ++
    List.ofFn (fun i ↦ if b.neg i then (1 : ℚ) else 0) ++ data

def Link.encode (l : Link) : List ℚ :=
  [(l.id : ℚ), (l.left : ℚ), (l.right : ℚ), (l.keys.length : ℚ)] ++ l.keys.map Nat.cast

/-- The header contains the physical label count, bag count and link count.
The dimension and arity fields make all records self-delimiting. Only these data
are supplied to the refinement program. -/
def SumTree.encode (T : SumTree) (n : ℕ) : List ℚ :=
  [(n : ℚ), (T.bags.length : ℚ), (T.links.length : ℚ)] ++
    T.bags.flatMap Bag.encode ++ T.links.flatMap Link.encode

/-- Every old link survives with its old physical bipartition. Tracking its ordered
ends lets us use the left component on both sides of the equality. -/
def OldLinks (n : ℕ) (T U : SumTree) : Prop :=
  ∀ l ∈ T.links, ∃ k ∈ U.links, k.id = l.id ∧ k.keys = l.keys ∧
    U.leftShore k n = T.leftShore l n

/-- A checkpoint at event count `j` on this program's run. Some rational tape
holds the entire self-delimiting tree record starting at cell zero. The input
already occupies such a tape at count zero. -/
def Checkpoint (n : ℕ) (p : IntegerTape.Program) (start : IntegerTape.Store) (trace : IntegerTape.Trace)
    (j : ℕ) (T : SumTree) : Prop :=
  j ≤ trace.length ∧ ∃ stack store tape,
    IntegerTape.Reach none IntegerTape.noCalls [some p] start (trace.take j) stack store ∧
    ∀ i : Fin (T.encode n).length, (store.rat tape).cell i.val = (T.encode n)[i]

/-- Successive local substitutions at strictly increasing checkpoints. The two
indices of a resulting state are its number of splits and its checkpoint time.
A K4 absorption belongs to the formation of the split pieces. -/
inductive History (n : ℕ) (original : SumTree) (seen : ℕ → SumTree → Prop) :
    SumTree → ℕ → ℕ → Prop where
  | start : seen 0 original → History n original seen original 0 0
  | display {T U k i j} : History n original seen T k i → Redisplay n T U →
      i < j → seen j U → History n original seen U k j
  | split {T U k i j} : History n original seen T k i → Split n T U →
      i < j → seen j U → History n original seen U (k + 1) j
  | absorb {T U k i j} : History n original seen T k i → Absorb n original T U →
      i < j → seen j U → History n original seen U k j

/-- All bounds measure increments from the supplied proper tree. A split contributes
at most two bags, and each new triangle link has two copies of three elements. -/
def Refinement (n : ℕ) (T U : SumTree) (seen : ℕ → SumTree → Prop) : Prop :=
  StarOutput T U ∧ OldLinks n T U ∧ (T.triangleIncidences = 0 → U = T) ∧
  ∃ s ≤ T.triangleIncidences, (∃ j, History n T seen U s j) ∧
    U.bags.length ≤ T.bags.length + 2 * s ∧ U.occurrences ≤ T.occurrences + 12 * s

end GroupOptimization.StarRefinement
