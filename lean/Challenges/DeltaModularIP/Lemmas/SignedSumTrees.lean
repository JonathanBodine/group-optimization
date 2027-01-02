module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity
public import Challenges.GroupConstrainedIP.NodeDisplays
public import Challenges.DeltaModularIP.Shared.SumTrees
public import Challenges.DeltaModularIP.Shared.Matroids

/-!
# Signed sum trees and regular recovery (Appendices B.8 and B.9)

Matroid grounds are subsets of a finite label type. At a split we append fresh labels to
each shore. In a tree the two occurrences of a virtual element have the same label, with a
local choice of sign at each end. In the graph construction edge labels distinguish even
parallel edges and loops.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace SignedSumTrees

variable {E : Type} {n k s : ℕ}

/-- Lemma B.17 (Signed factorization). The last s columns are fresh.
The old columns keep their labels in X. -/
structure Factor (X : Finset (Fin n)) (s : ℕ) where
  rows : ℕ
  A : Matrix (Fin rows) (↥X ⊕ Fin s) ℤ

/-- Lemma B.17 (Signed factorization). Read the old labels in
increasing order, then f or the ordered triple. -/
def Factor.encode {X : Finset (Fin n)} (L : Factor X s) : Value :=
  .vec L.rows fun i ↦ .pair
    (.integerVector fun j : Fin X.card ↦ L.A i (.inl (X.orderIsoOfFin rfl j)))
    (.integerVector fun j : Fin s ↦ L.A i (.inr j))

/-- Lemma B.17 (Signed factorization). A new singleton is neither a loop nor a coloop. A new
triple is a triangle containing no cocircuit and its all-ones vector is in the integer kernel. -/
def Factor.Valid {X : Finset (Fin n)} (L : Factor X s) : Prop :=
  FullTU L.A ∧ (∃ M, ColumnMatroid L.A M ∧ SeparatorEnd M (Set.range Sum.inr)) ∧
    (s = 3 → L.A *ᵥ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) = 0)

/-- Lemma B.17(2) (Signed factorization). Cyclic differences in the
given order, indexed starting at zero. -/
def cycd (z : Fin 3 → ℤ) : Fin 3 → ℤ := ![z 2 - z 0, z 0 - z 1, z 1 - z 2]

/-- Lemma B.17 (Signed factorization). The factor cycles agree on the new labels in
the binary sum. The integer kernel uses the specified signed matching rule instead. -/
def Factorization (A : Matrix (Fin k) (Fin n) ℤ) (X : Finset (Fin n)) (s : ℕ)
    (matchZ : (Fin s → ℤ) → (Fin s → ℤ) → Prop) (out : Value) : Prop :=
  ∃ (L : Factor X s) (R : Factor Xᶜ s), out = .pair L.encode R.encode ∧ L.Valid ∧ R.Valid ∧
    (∀ z, z ∈ dual (row₂ A) ↔ ∃ t : Fin s → ZMod 2,
      Sum.elim (fun i ↦ z i.val) t ∈ dual (row₂ L.A) ∧
      Sum.elim (fun i ↦ z i.val) t ∈ dual (row₂ R.A)) ∧
    ∀ z, A *ᵥ z = 0 ↔ ∃ a b : Fin s → ℤ,
      L.A *ᵥ Sum.elim (fun i ↦ z i.val) a = 0 ∧
      R.A *ᵥ Sum.elim (fun i ↦ z i.val) b = 0 ∧ matchZ a b

/-- Lemma B.17 (Signed factorization). The input is A and the shore mask. Width at most
three means that all rational registers are in {0, ±1}, by the numerator and denominator
length formula. The same run pays the polynomial word charge and counts all Appendix A
operations, including index and Boolean operations, pair formation and array access. -/
def FactorRun (q : Program) (C d : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (X : Finset (Fin n))
    (accept : Value → Prop) : Prop :=
  let input := start (.pair (.integerMatrix A) (.mask X))
  ∃ t out a, q.Exec input t out ∧ t.calls = 0 ∧ t.time ≤ (k + n + 2)^d ∧ t.bits ≤ 3 ∧
    Interface.Operations q input a out ∧ a ≤ C * k * n^2 ∧ accept out

/-- Claim B.P. The basic unit columns I₁ and I₂ are in X and Y respectively.
The lower rows vanish on X, giving the block form [I Q₁ 0 C / 0 0 I Q₂]. -/
def StandardForm {p q : ℕ} (B : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ)
    (X : Set (Fin n)) : Prop :=
  (∃ J : (Fin p ⊕ Fin q) ↪ Fin n, B.submatrix id J = 1 ∧
    (∀ i, J (.inl i) ∈ X) ∧ ∀ i, J (.inr i) ∉ X) ∧
  ∀ i, ∀ j ∈ X, B (.inr i) j = 0

/-- Claim B.P. Normalize the unit pivot in a lower row and clear its
column in every other row, keeping the original column labels. -/
def LowerPivot {p q : ℕ} (B B' : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ) : Prop :=
  ∃ (i : Fin q) (j : Fin n), let a := B (.inr i) j
    IsUnit a ∧ ∀ u v, B' u v = if u = .inr i then a * B (.inr i) v
      else B u v - B u j * a * B (.inr i) v

/-- Lemma B.19 (Star refinement). Cographic bags are distinguished by
the supplied representation. -/
def Bag.cographic (b : Bag) : Bool :=
  match b.kind with
  | .cographic .. => true
  | _ => false

/-- Lemma B.19 (Star refinement). Process precisely the cographic bags
carrying a virtual triangle. -/
def SignedTree.processed (S : SignedTree) (b : Bag) : Prop :=
  b.cographic ∧ ∃ l, VirtualTriangle S b l

/-- Lemma B.19 (Star refinement). The count t₀ counts a triangle at
both ends if both are cographic. -/
def SignedTree.t₀ (S : SignedTree) : ℕ :=
  ((S.bags.filter Bag.cographic).map fun b ↦
    (S.links.filter fun l ↦ decide (VirtualTriangle S b l)).length).sum

/-- Lemma B.19 (Star refinement). Count both real and virtual element occurrences. -/
def SignedTree.occurrences (S : SignedTree) : ℕ := (S.bags.map Bag.cols).sum

/-- Lemma B.19 (Star refinement). For labels in the current bag, cls records membership
in the list of a core edge. The value some j assigns the label to edge j and none marks
a free coordinate (a bridge). Values outside the bag and the order within each list are
immaterial. The bag matrices encode the comparison signs. Bag.Allows reads the signed
equations, and Replacement preserves the exposed boundary relation over ℤ and 𝔽₂. -/
structure Core where
  vertices : ℕ
  edges : ℕ
  K : Polyhedra.Digraph vertices edges
  cls : ℕ → Option (Fin edges)

/-- Lemma B.19 (Star refinement), the core. Contract bridges and all but one edge of
each series class. The vertex map identifies exactly the components of the contracted
edges. Edge orientations in the core are arbitrary reference directions. -/
def Core.Realizes (C : Core) (b : Bag) : Prop :=
  ∃ (v : ℕ) (H : Polyhedra.Digraph v b.cols) (M : Matroid (Fin b.cols))
    (keep : Fin C.edges ↪ Fin b.cols) (q : Fin v → Fin C.vertices),
    b.kind = .cographic v H ∧ DirectedCographic b H ∧ ColumnMatroid b.A M ∧
    (∀ i, C.cls (b.label i) = none ↔ M.IsLoop i) ∧
    (∀ i j, C.cls (b.label i) = some j ↔ i = keep j ∨ M.IsCircuit {i, keep j} ∧ i ≠ keep j) ∧
    Function.Surjective q ∧
    (∀ u w, q u = q w ↔ Relation.EqvGen
      (fun x y ↦ ∃ i ∉ Set.range keep, H.tail i = x ∧ H.head i = y) u w) ∧
    ∀ j, s(C.K.tail j, C.K.head j) = s(q (H.tail (keep j)), q (H.head (keep j)))

/-- Lemma B.19 (Star refinement), splitting a projected bond. Core edges crossing the shore A. -/
def Core.cut (C : Core) (A : Set (Fin C.vertices)) : Set (Fin C.edges) :=
  {i | ¬ (C.K.tail i ∈ A ↔ C.K.head i ∈ A)}

/-- Lemma B.19 (Star refinement), splitting a projected bond. Project
separator labels to their core edges. -/
def Core.projection (C : Core) (l : Link) : Set (Fin C.edges) :=
  {j | ∃ a ∈ l.D, C.cls a = some j}

/-- Lemma B.19 (Star refinement), splitting a projected bond. Cap the opposite shore at a single
vertex. Old labels stay on their core edges and the fresh triple occupies the three cut edges. -/
def Core.Capped (C : Core) (b : Bag) (A : Set (Fin C.vertices)) (m c : Bag) (l : Link) :
    Prop :=
  l.keys.length = 3 ∧ l.atBag m ∧ l.atBag c ∧
  ∃ (L : Core) (q : Fin C.vertices → Fin L.vertices) (ι : Fin L.edges ↪ Fin C.edges),
    L.Realizes c ∧ Function.Surjective q ∧
    (∀ u w, q u = q w ↔ u = w ∨ (u ∉ A ∧ w ∉ A)) ∧
    Set.range ι = {i | C.K.tail i ∈ A ∨ C.K.head i ∈ A} ∧
    (∀ i, s(L.K.tail i, L.K.head i) = s(q (C.K.tail (ι i)), q (C.K.head (ι i)))) ∧
    (∀ a ∈ b.labels ∩ c.labels, (L.cls a).map ι = C.cls a) ∧
    ι '' L.projection l = C.cut A

/-- Lemma B.19 (Star refinement), composition. The exposed labels of a
replacement are all its labels except those matched internally. -/
def exposed (bs : List Bag) (ls : List Link) : Set ℕ :=
  {a | ∃ b ∈ bs, a ∈ b.labels} \ {a | ∃ l ∈ ls, a ∈ l.D}

/-- Lemma B.19 (Star refinement), composition. Match on the internal
separators and retain the exposed values. -/
def traceOn {R : Type} [CommRing R] (bs : List Bag) (D : Set ℕ) (x : ℕ → R) : Prop :=
  ∃ y : ℕ → R, Set.EqOn y x D ∧ ∀ b ∈ bs, b.Allows y

/-- Lemma B.19 (Star refinement), composition. Reroute the old links to the bags holding their
copies, preserving the boundary relation over both rings. Unaffected bags are identical. -/
def Replacement (n : ℕ) (S U : SignedTree) (old new : List Bag) (lost added : List Link) :
    Prop :=
  let reroute := fun i j ↦ if i ∈ old.map Bag.id then j ∈ new.map Bag.id else i = j
  let boundary := exposed old lost
  U.Labelled n ∧ (∀ b ∈ new, TU b.A) ∧
  (∃ keep, S.bags.Perm (old ++ keep) ∧ U.bags.Perm (new ++ keep)) ∧
  (∃ ls ks, S.links.Perm (lost ++ ls) ∧ U.links.Perm (added ++ ks) ∧
    List.Forall₂ (fun l k ↦ l.id = k.id ∧ l.keys = k.keys ∧
      reroute l.left k.left ∧ reroute l.right k.right) ls ks) ∧
  boundary = exposed new added ∧
  (∀ x : ℕ → ℤ, traceOn old boundary x ↔ traceOn new boundary x) ∧
  ∀ x : ℕ → ZMod 2, traceOn old boundary x ↔ traceOn new boundary x

/-- Lemma B.19 (Star refinement), splitting and equal stars. A middle bag on three vertices
carries the old triangles on the chosen bond and the new cap triples as directed cycles. -/
def Middle (m : Bag) (layers : Set Link) : Prop :=
  ∃ G : Polyhedra.Digraph 3 m.cols, m.kind = .graphic 3 G ∧ DirectedGraphic m G ∧
    m.labels = {a | ∃ l ∈ layers, a ∈ l.D} ∧
    ∀ l ∈ layers, StarRefinement.DirectedTriangle G (m.label ⁻¹' l.D)

/-- Lemma B.19 (Star refinement), splitting and equal stars. Cut a projected three-edge bond
and keep both capped cores, or move repeated copies of a vertex star to a single middle bag. -/
def SplitCore (n : ℕ) (S U : SignedTree) : Prop :=
  ∃ (b m : Bag) (C : Core) (A : Set (Fin C.vertices)),
    C.Realizes b ∧ (C.cut A).ncard = 3 ∧
    let selected := {l | VirtualTriangle S b l ∧ C.projection l = C.cut A}
    selected.Nonempty ∧
    ((2 ≤ A.ncard ∧ 2 ≤ Aᶜ.ncard ∧ ∃ c d l k,
      C.Capped b A m c l ∧ C.Capped b Aᶜ m d k ∧ Middle m (selected ∪ {l, k}) ∧
      Replacement n S U [b] [c, m, d] [] [l, k]) ∨
     (A.ncard = 1 ∧ selected.Nontrivial ∧ ∃ d k,
      C.Capped b Aᶜ m d k ∧ Middle m (insert k selected) ∧
      Replacement n S U [b] [m, d] [] [k]))

/-- Lemma B.19 (Star refinement). Absorb a bare K₄ cap across a fresh link.
`castSucc` preserves the old vertex indices. The three other edges become
spokes from the triangle vertices to the new center `Fin.last v`. -/
def Absorb (n : ℕ) (original S U : SignedTree) : Prop :=
  ∃ (b m g : Bag) (l : Link) (v : ℕ) (K : Polyhedra.Digraph 4 b.cols)
    (G : Polyhedra.Digraph v m.cols) (H : Polyhedra.Digraph (v + 1) g.cols),
    b.kind = .cographic 4 K ∧ b.cols = 6 ∧ DirectedCographic b K ∧
    Function.Injective (fun i ↦ s(K.tail i, K.head i)) ∧ Star K (b.label ⁻¹' l.D) ∧
    l.id ∉ original.links.map Link.id ∧ l.atBag b ∧ l.atBag m ∧
    m.kind = .graphic v G ∧ DirectedGraphic m G ∧
    StarRefinement.DirectedTriangle G (m.label ⁻¹' l.D) ∧
    g.kind = .graphic (v + 1) H ∧ DirectedGraphic g H ∧
    (∀ i, m.label i ∉ l.D → ∃ j, g.label j = m.label i ∧
      H.tail j = (G.tail i).castSucc ∧ H.head j = (G.head i).castSucc) ∧
    (∀ i, m.label i ∈ l.D → ∃ j, g.label j ∈ b.labels \ l.D ∧
      s(H.tail j, H.head j) = s((G.tail i).castSucc, Fin.last v)) ∧
    Replacement n S U [b, m] [g] [l] []

/-- Lemma B.19 (Star refinement). Refined cores and graphic middle bags arise by the bond
and star splits, redisplaying the lists on the same core, and absorbing bare K₄ caps. -/
def RefinementStep (n : ℕ) (original S U : SignedTree) : Prop :=
  SplitCore n S U ∨ Absorb n original S U ∨
  ∃ b c C, S.processed b ∧ Core.Realizes C b ∧ Core.Realizes C c ∧
    Replacement n S U [b] [c] [] []

/-- Lemma B.19 (Star refinement). Keep the unprocessed bags with their matrices and each
original separator. Intermediate cores need not satisfy the final size condition. -/
def Refines (n : ℕ) (S U : SignedTree) : Prop :=
  Relation.ReflTransGen (RefinementStep n S) S U ∧
    (∀ b ∈ S.bags, ¬ S.processed b → b ∈ U.bags) ∧
    (∀ l ∈ S.links, ∃ k ∈ U.links, k.id = l.id ∧ k.keys = l.keys) ∧
    U.bags.length ≤ S.bags.length + 2 * S.t₀ ∧ U.occurrences ≤ S.occurrences + 12 * S.t₀

/-- Lemma B.19 (Star refinement). Unprocessed bags retain their graphs,
including isolated vertices and endpoint order. -/
def graphInput {v : ℕ} (a c : Fin n → Fin v) : Value :=
  .pair (.idx v) (.pair (.vec n fun i ↦ .idx (a i).val) (.vec n fun i ↦ .idx (c i).val))

/-- Lemma B.19 (Star refinement). Tags 1, 2 and 3 designate graphic, cographic and R₁₀ bags,
respectively. `SignedSumTree.indexedModelCode` uses 0, 1 and 2 and gives the five bits of
each R₁₀ column. Here each column is named by its class in the fixed representation `R₁₀`. -/
def Bag.encode (b : Bag) : Value :=
  let display := match b.kind with
    | .graphic _ G => Value.pair (.idx 1) (graphInput G.tail G.head)
    | .cographic _ H => Value.pair (.idx 2) (graphInput H.tail H.head)
    | .sporadic cls => Value.pair (.idx 3) (.vec b.cols fun i ↦ .idx (cls i).val)
  .pair (.pair (.idx b.id) (.integerMatrix b.A))
    (.pair (.vec b.cols fun i ↦ .pair (.idx (b.label i)) (.bit (b.neg i))) display)

/-- Lemma B.19 (Star refinement). In place of the two local positions of a virtual pair
in a rooted `SignedSumTree`, a link lists their common label. The identification sign
is the product of the two local signs encoded by `neg`. The matrix T is a promise. -/
def SignedTree.encode (S : SignedTree) (n : ℕ) : Value :=
  .pair (.idx n) (.pair (.ofList Bag.encode S.bags) (.ofList (fun l ↦
    .pair (.pair (.idx l.id) (.pair (.idx l.left) (.idx l.right)))
      (.ofList .idx l.keys)) S.links))

/-- Lemma B.19 (Star refinement). Number bags and links by their positions in the input S.
Real labels stay below n and virtual labels start at n in separator order. For the output
U, retain these numbers and append fresh names in output order. Validity makes the three
input lists duplicate-free and accounts for every endpoint and every virtual occurrence. -/
def SignedTree.compactEncoding (S : SignedTree) (n : ℕ) (U : SignedTree) : Value :=
  let index := fun (old new : List ℕ) ↦ (old ++ new.filter (fun i ↦ i ∉ old)).idxOf
  let bag := index (S.bags.map Bag.id) (U.bags.map Bag.id)
  let link := index (S.links.map Link.id) (U.links.map Link.id)
  let key := index (S.links.flatMap Link.keys) (U.links.flatMap Link.keys)
  let label := fun a ↦ if a < n then a else n + key a
  let bags := U.bags.map fun b ↦ { b with id := bag b.id, label := label ∘ b.label }
  let links := U.links.map fun l ↦
    { id := link l.id, left := bag l.left, right := bag l.right, keys := l.keys.map label : Link }
  SignedTree.encode ⟨bags, links⟩ n

/-- Lemma B.19 (Star refinement). Both the running time and the register width are bounded in terms
of the sum of the number of real labels, bags, links and link keys, all bag matrix dimensions and
all graph vertex counts. Endpoints are bounded by the vertex counts. Renaming preserves this sum. -/
def SignedTree.inputSize (S : SignedTree) (n : ℕ) : ℕ :=
  n + S.bags.length + S.links.length + (S.links.flatMap Link.keys).length +
    (S.bags.map fun b ↦ b.rows + b.cols + match b.kind with
      | .graphic v _ | .cographic v _ => v
      | .sporadic _ => 0).sum

/-- B.9, graphs, charts and paths. Each tree has its own numbered vertices and a subset
of the common labels E. Endpoints outside that subset are ignored. A connected
multigraph with one more vertex than edges is a tree, including the one-vertex case. -/
structure LabelTree (E : Type) where
  edges : Set E
  vertices : ℕ
  tail : E → Fin vertices
  head : E → Fin vertices
  size : vertices = edges.ncard + 1
  connected : ∀ u v, Relation.EqvGen (fun x y ↦ ∃ i ∈ edges, tail i = x ∧ head i = y) u v

/-- B.9, paths. An edge lies on the u-v path precisely when deleting it separates u and v. -/
def LabelTree.path (T : LabelTree E) (u v : Fin T.vertices) : Set E :=
  {i ∈ T.edges | ¬ Relation.EqvGen
    (fun x y ↦ ∃ j ∈ T.edges, j ≠ i ∧ T.tail j = x ∧ T.head j = y) u v}

/-- Theorem B.21 (Graphic approximation). Codimension budget z for the containing space. -/
def z (b : ℕ) : ℕ := b + 12 * 2^b + 2

/-- Theorem B.21 (Graphic approximation). The parcel bound c̄_z for at
most 2^z classes and 4·2^z + 1 parts. -/
def parcelBound (z : ℕ) : ℕ := 2^z * (1 + (4 * 2^z + 1)^2)

/-- Theorem B.21 (Graphic approximation). The permitted final symmetric distance c_b. -/
def graphicBound (b : ℕ) : ℕ := 2 * b + z b + 2 * parcelBound (z b)

/-- Theorem B.21 (Graphic approximation) and Claim B.Q (Assembly). A successful
answer gives a graph whose cut space has symmetric distance at most k from V.
Compact the graph since isolated vertices do not affect its cut space. -/
def GraphAnswer (V : BinarySpace (Fin n)) (k : ℕ) (out : Value) : Prop :=
  ∃ (p : ℕ) (a c : Fin n → Fin p), dsym V (cutSpace a c) ≤ k ∧
    out = withResult (indexedGraph a c)

/-- Theorem B.21 (Graphic approximation). Failure is allowed only if no graph
meets the input budget. A successful answer must always meet the output budget. -/
def GraphicReply (V : BinarySpace (Fin n)) (b : ℕ) (out : Value) : Prop :=
  (¬ (∃ V', GraphicSpace V' ∧ dsym V V' ≤ b) ∧ out = noResult) ∨
    GraphAnswer V (graphicBound b) out

/-! ## B.9. The data available at the assembly step -/

/-- Claim B.Q (Assembly), Steps 3–4. Rows of the chart on T ⊔ Z, the tree on B, and
the guessed correction in each corrected class (none for an uncorrected class). The
two endpoints of a path in the contracted tree coincide for an internal element. -/
structure Parcels (n : ℕ) where
  T : Set (Fin n)
  Z : Set (Fin n)
  F : Matrix T (Fin n) (ZMod 2)
  F' : Matrix Z (Fin n) (ZMod 2)
  correction : Fin n → Option (T → ZMod 2)
  TB : LabelTree (Fin n)
  a : Fin n → Fin TB.vertices
  c : Fin n → Fin TB.vertices

namespace Parcels

variable (D : Parcels n)

/-- Claim B.Q (Assembly). The containing space V̂, spanned by the two blocks of chart rows. -/
def Vhat : BinarySpace (Fin n) :=
  Submodule.span (ZMod 2) (Set.range D.F.row ∪ Set.range D.F'.row)

/-- Claim B.Q (Assembly). The elements of one class have the same column of F'. -/
def SameClass (i j : Fin n) : Prop := D.F'.col i = D.F'.col j

/-- Claim B.Q (Assembly), Step 3. Uncorrected classes use `none`, and `Valid` fixes the zero
class at `some 0`. For any other corrected class, record a column of F or the coordinatewise
majority of three columns. In the proof, an empty path justifies the first guess and three
pairwise edge-disjoint paths justify the second. This predicate checks only the formulas. -/
def GuessedCorrection (i : Fin n) (ω : D.T → ZMod 2) : Prop :=
  (D.F'.col i = 0 ∧ ω = 0) ∨ (∃ j, D.SameClass i j ∧ ω = D.F.col j) ∨
    ∃ j : Fin 3 ↪ Fin n, (∀ a, D.SameClass i (j a)) ∧
      ∀ x, let f := fun a ↦ D.F x (j a)
        ω x = f 0 * f 1 + f 0 * f 2 + f 1 * f 2

/-- Claim B.Q (Assembly). The path of an internal element does not cross any edge of B. -/
def Internal (i : Fin n) : Prop := D.a i = D.c i

/-- Claim B.Q (Assembly). Known path π(i) in a corrected class. For an uncorrected class
only the path in the contracted tree is used, so the default zero is immaterial. -/
def knownPath (i : Fin n) : Set (Fin n) :=
  {e | ∃ x : D.T, x.val = e ∧ D.F x i + (D.correction i).getD 0 x ≠ 0}

/-- Claim B.Q (Assembly). Chart identity, Step 4 size bounds and tests. The guessed
row g of Y_Z gives the corresponding row of Y_B by adding g F' to the row of F. -/
def Valid (z : ℕ) : Prop :=
  Disjoint D.T D.Z ∧ D.Z.ncard ≤ z ∧
  (∀ x, ∀ j ∈ D.T ∪ D.Z, D.F x j = if x.val = j then 1 else 0) ∧
  (∀ x, ∀ j ∈ D.T ∪ D.Z, D.F' x j = if x.val = j then 1 else 0) ∧
  D.TB.edges ⊆ D.T ∧ D.TB.edges.ncard ≤ 4 * 2^z ∧
  (∀ i j, D.SameClass i j → D.correction i = D.correction j) ∧
  (∀ i, D.F'.col i = 0 → D.correction i = some 0) ∧
  (∀ i ω, D.correction i = some ω → D.GuessedCorrection i ω) ∧
  (∀ x : D.T, x.val ∈ D.TB.edges → ∃ g : D.Z → ZMod 2, ∀ i,
    x.val ∈ D.TB.path (D.a i) (D.c i) ↔ D.F x i + g ⬝ᵥ D.F'.col i ≠ 0) ∧
  ∀ i, (D.Internal i → (D.correction i).isSome) ∧
    ((D.correction i).isSome → D.knownPath i ∩ D.TB.edges = D.TB.path (D.a i) (D.c i))

/-- Claim B.Q (Assembly). A crossing parcel fixes both the class and
the unordered pair of end parts. -/
def SameCrossingParcel (i j : Fin n) : Prop :=
  ¬ D.Internal i ∧ ¬ D.Internal j ∧ D.SameClass i j ∧ s(D.a i, D.c i) = s(D.a j, D.c j)

/-- Claim B.Q (Assembly). The two flags of a crossing element are indexed by its end parts. -/
def Flag (i : Fin n) (O : Fin D.TB.vertices) : Prop :=
  ¬ D.Internal i ∧ (O = D.a i ∨ O = D.c i)

/-- Claim B.Q (Assembly). Π(i,j) is the support of Fᵢ + Fⱼ outside B. -/
def pathDifference (i j : Fin n) : Set (Fin n) :=
  {e | ∃ x : D.T, x.val = e ∧ D.F x i + D.F x j ≠ 0} \ D.TB.edges

/-- Claim B.Q (Assembly). Form blocks on T ∖ B by joining edges of each known internal path. -/
def block (e : Fin n) : Set (Fin n) :=
  {f ∈ D.T \ D.TB.edges | Relation.EqvGen
    (fun x y ↦ ∃ i, D.Internal i ∧ x ∈ D.knownPath i ∧ y ∈ D.knownPath i) e f}

/-- Claim B.Q (Assembly). O is an end part of every crossing parcel active at the block X. -/
def InDomain (X : Set (Fin n)) (O : Fin D.TB.vertices) : Prop :=
  ∀ i j, D.SameCrossingParcel i j → (D.pathDifference i j ∩ X).Nonempty → D.Flag i O

/-- Claim B.Q (Assembly). Each edge of T ∖ B is in one part tree. The entire block must be
assigned to that same part, which lies in its domain. A part with no edges has one vertex. -/
def Assigned (trees : Fin D.TB.vertices → LabelTree (Fin n)) : Prop :=
  (∀ e ∈ D.T \ D.TB.edges, ∃! O, e ∈ (trees O).edges) ∧
  ∀ O, ∀ e ∈ (trees O).edges, e ∈ D.T \ D.TB.edges ∧
    D.block e ⊆ (trees O).edges ∧ D.InDomain (D.block e) O

/-- Claim B.Q(i) (Assembly). Every nonempty known internal path is a path of its assigned tree. -/
def InternalPaths (trees : Fin D.TB.vertices → LabelTree (Fin n)) : Prop :=
  ∀ i, D.Internal i → (D.knownPath i).Nonempty →
    ∃ O u v, D.knownPath i = (trees O).path u v

/-- Claim B.Q(ii) (Assembly). Paths between flags in each end part give exactly the pieces of Π. -/
def FlagPaths (trees : Fin D.TB.vertices → LabelTree (Fin n))
    (v : ∀ O, Fin n → Fin (trees O).vertices) : Prop :=
  ∀ i j, D.SameCrossingParcel i j → ∀ O, D.Flag i O →
    (trees O).path (v O i) (v O j) = D.pathDifference i j ∩ (trees O).edges

/-- Claim B.Q (Assembly). Each tree edge slot holds `(true, endpoints)` or, if
absent, `(false, false)`. Internal paths use `(true, mask)` with a zero mask
if empty. Crossings use `(false, end parts)`. A flag gives a vertex index in
its part tree or `.bit false` if absent. No hidden graph is given. -/
def input (trees : Fin D.TB.vertices → LabelTree (Fin n))
    (v : ∀ O, Fin n → Fin (trees O).vertices) : Value :=
  let encodeTree := fun T : LabelTree (Fin n) ↦ Value.pair (.idx T.vertices)
    (.vec n fun i ↦ if i ∈ T.edges then .pair (.bit true) (.endpoints (T.tail i, T.head i))
      else .pair (.bit false) (.bit false))
  .pair (encodeTree D.TB) (.pair
    (.vec n fun i ↦ if D.Internal i then .pair (.bit true) (.mask (D.knownPath i).toFinset)
      else .pair (.bit false) (.endpoints (D.a i, D.c i)))
    (.vec D.TB.vertices fun O ↦ .pair (encodeTree (trees O))
      (.vec n fun i ↦ if D.Flag i O then .idx (v O i).val else .bit false)))

end Parcels

/-! ## B.9. Position systems and covers -/

/-- Claim B.R (Gluing along covers). One fixed vertex in each tree
covers all flags. Each flag must be at the chosen vertex in the first
tree or at the chosen vertex in the second tree, possibly both. -/
def Cover {M V W : Type} (x : M → V) (y : M → W) : Prop :=
  ∃ p p', ∀ m, x m = p ∨ y m = p'

/-- Claim B.R (Gluing along covers). Embed the labelled edges without changing their endpoints,
up to orientation. The assigned vertex is the unique closest vertex of this subtree. -/
def ProjectsTo {M : Type} (T X : LabelTree E) (v : M → Fin T.vertices)
    (ϖ : M → Fin X.vertices) : Prop :=
  ∃ f : Fin X.vertices ↪ Fin T.vertices,
    (∀ e ∈ X.edges, s(T.tail e, T.head e) = s(f (X.tail e), f (X.head e))) ∧
    ∀ m u, u ≠ ϖ m →
      (T.path (v m) (f (ϖ m))).ncard < (T.path (v m) (f u)).ncard

end SignedSumTrees

open SignedSumTrees

/-! ## Numbered statements -/

/-- Lemma B.17 (Signed factorization). A and both output factors are TU of full row rank. At
connectivity one with both ranks at least two, form a proper 2-sum. For a proper 3-sum assume
M is connected with no such unsplit cut. Use an unsplit cut of connectivity two with at least
four elements and rank at least three on each shore. Matching opposite singleton entries or
opposite cyclic differences on the new (1,1,1) triangles recovers the integer kernel of A
exactly. Both constructions use O(kn²) Appendix A operations with ternary register values. -/
theorem signedFactorization :
    ∃ (q₂ q₃ : Program) (C d : ℕ), ∀ {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
      (M : Matroid (Fin n)) (𝒟 : Set (Set (Fin n))) (X : Finset (Fin n)),
      FullTU A → ColumnMatroid A M → Separators M 𝒟 →
      (RankOneCut M X → FactorRun q₂ C d A X
        (Factorization A X 1 (fun a b ↦ a 0 + b 0 = 0))) ∧
      (RankTwoCut M 𝒟 X → FactorRun q₃ C d A X
        (Factorization A X 3 (fun a b ↦ cycd a + cycd b = 0))) := by
  sorry

/-- Claim B.P (the reference pair, proof of Lemma B.17). Assume the rank-two case,
its TU standard form B with the row space of A, and two independent columns u₁,u₂
of C. Lower-row pivots preserving [I Q₁] expose ±(u₁ + ηu₂) for some sign η. -/
theorem referencePairSign {k n p q : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (M : Matroid (Fin n)) (𝒟 : Set (Set (Fin n))) (X : Set (Fin n))
    (B : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ) (u₁ u₂ : Fin p → ℤ)
    (hA : FullTU A) (hM : ColumnMatroid A M) (h𝒟 : Separators M 𝒟)
    (hcut : RankTwoCut M 𝒟 X) (hB : TU B) (hrow : row B = row A) (hform : StandardForm B X)
    (h₁ : ∃ j ∈ Xᶜ, ∀ i, B (.inl i) j = u₁ i)
    (h₂ : ∃ j ∈ Xᶜ, ∀ i, B (.inl i) j = u₂ i)
    (hind : LinearIndependent ℚ ![fun i ↦ (u₁ i : ℚ), fun i ↦ (u₂ i : ℚ)]) :
    ∃ (η : ℤˣ) (B' : Matrix (Fin p ⊕ Fin q) (Fin n) ℤ), TU B' ∧
      Relation.ReflTransGen LowerPivot B B' ∧ (∀ i, ∀ j ∈ X, B' (.inl i) j = B (.inl i) j) ∧
      ∃ (j : Fin n) (ε : ℤˣ), ∀ i, B' (.inl i) j = ε.val * (u₁ i + η.val * u₂ i) := by
  sorry

/-- Lemma B.18 (Proper sums and unsplitting). Every subset F of X has the same rank in M
and M_X. The rank of (X ∖ F) ∪ Y in M is the rank of (X ∖ F) ∪ S in M_X plus the full
rank of M_Y minus the separator correction k. Thus F has the same connectivity in M and
M_X. For nonempty S, connectedness passes from M to M_X. For |S| = 3, reducedness also
passes from M to M_X. At connectivity zero no triangle splits. At connectivity one assume
connectedness and both shore ranks at least two. At connectivity two assume reducedness
and both ranks at least three. Moving each split triangle's singleton to its majority
side preserves connectivity and both ranks, r(W) = r(X) and r(E ∖ W) = r(E ∖ X). -/
theorem properSumsAndUnsplitting {E : Type} [Fintype E] (M : Matroid E) :
    (∀ MX MY, TwoBags M MX MY →
      let S := MX.E ∩ MY.E
      let X := MX.E \ S
      let Y := MY.E \ S
      -- The line of supported cycles has dimension one on a triangle and zero otherwise.
      let k := S.ncard - (if S.ncard = 3 then 1 else 0)
      (∀ F ⊆ X, r M F = r MX F ∧
        r M ((X \ F) ∪ Y) + k = r MX ((X \ F) ∪ S) + r MY MY.E ∧
        connectivity M F = connectivity MX F) ∧
      (Connected M → 1 ≤ S.ncard → Connected MX) ∧
      (Reduced M → S.ncard = 3 → Reduced MX)) ∧
    ∀ (𝒟 : Set (Set E)) (X : Set E), 𝒟.PairwiseDisjoint id →
      (∀ D ∈ 𝒟, D.ncard = 3 ∧ M.IsCircuit D) → X ⊆ M.E →
      let W := unsplitShore 𝒟 X
      (connectivity M X = 0 → Unsplit 𝒟 X) ∧
      (Connected M → RankOneCut M X →
        Unsplit 𝒟 W ∧ RankOneCut M W ∧ r M W = r M X ∧ r M (M.E \ W) = r M (M.E \ X)) ∧
      (Reduced M → connectivity M X = 2 → 3 ≤ r M X → 3 ≤ r M (M.E \ X) →
        Unsplit 𝒟 W ∧ W ⊆ M.E ∧ connectivity M W = 2 ∧
        r M W = r M X ∧ r M (M.E \ W) = r M (M.E \ X)) := by
  sorry

/-- Lemma B.19 (Star refinement). For each separator D, both incident bags have size ≥ 2|D| + 1.
Cographic bags with virtual triangles have 3-connected simplifications on at least four elements.
Their virtual triangles carry (1,1,1). Refine such bags into cographic cores and graphic middle bags
so each cographic virtual triangle is a coherently directed star. Preserve all other bags,
properness, binary cycles and the integer kernel. Add at most 2t₀ bags and 12t₀ element occurrences.
With compact bag, link and virtual labels, time and register width are polynomial in `inputSize`. -/
theorem starRefinement :
    ∃ (q : Program) (d e : ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (S : SignedTree),
      S.Valid n false → S.RepresentsT T →
      let encode := S.compactEncoding n
      BitRun q d e (S.inputSize n) (encode S) fun out ↦
        ∃ U : SignedTree, out = encode U ∧ U.Valid n true ∧ U.RepresentsT T ∧
          Refines n S U := by
  sorry

/-- Lemma B.20 (A rank witness). Every simple three-connected regular matroid outside the
graphic, cographic and R₁₀ cases has a cut of connectivity two with both ranks at least four. -/
theorem rankWitness {E : Type} [Fintype E] (M : Matroid E) (hs : Simple M)
    (hc : ThreeConnectedMatroid M) (hr : RegularMatroid M)
    (hg : ¬ Graphic M) (hco : ¬ Graphic M.dual) (h₁₀ : ¬ IsR₁₀ M) :
    ∃ X ⊆ M.E, connectivity M X = 2 ∧ 4 ≤ r M X ∧ 4 ≤ r M (M.E \ X) := by
  sorry

/-- Theorem B.21 (Graphic approximation). For fixed b, return a graph encoded by `indexedGraph`
within symmetric distance c_b or report failure. Failure is impossible if some cut space is
within b. The binary basis has constant width and r ≤ N, so bit time is polynomial in N + 1. -/
theorem graphicApproximation (b : ℕ) :
    ∃ (q : Program) (d e : ℕ), ∀ {r N : ℕ} (A : Matrix (Fin r) (Fin N) (ZMod 2)),
      LinearIndependent (ZMod 2) A.row →
      StrongRun q d e (r + N) (binaryInput A) (GraphicReply (binarySpan A) b) := by
  sorry

/-- Claim B.Q (Assembly, proof of Theorem B.21). Assume the chart, classes,
corrected paths and tested contracted tree of Steps 3–4. Given Step 5's assignment
to domain parts and part trees with flag positions satisfying (i) and (ii),
construct a graph within symmetric distance z + 2c̄_z of V̂ in polynomial time. -/
theorem assembly (b : ℕ) :
    ∃ (q : Program) (d e : ℕ), ∀ {N : ℕ} (D : Parcels N)
      (trees : Fin D.TB.vertices → LabelTree (Fin N))
      (v : ∀ O, Fin N → Fin (trees O).vertices),
      D.Valid (z b) → D.Assigned trees → D.InternalPaths trees → D.FlagPaths trees v →
      StrongRun q d e N (D.input trees v) (GraphAnswer D.Vhat (z b + 2 * parcelBound (z b))) := by
  sorry

/-- Claim B.R (Gluing along covers, proof of Theorem B.21). In Step 6 the blocks
have disjoint edge sets and each tree has a position system on the same finite
flags. Whenever each pair admits a cover, glue the trees at vertices and place
the flags so that projection to each subtree recovers its given positions. -/
theorem gluingAlongCovers {E ι M : Type} [Fintype E] [Fintype ι] [Fintype M]
    (X : ι → LabelTree E) (ϖ : ∀ i, M → Fin (X i).vertices)
    (hdisj : Pairwise fun i j ↦ Disjoint (X i).edges (X j).edges)
    (hc : Pairwise fun i j ↦ Cover (ϖ i) (ϖ j)) :
    ∃ (T : LabelTree E) (v : M → Fin T.vertices), T.edges = ⋃ i, (X i).edges ∧
      ∀ i, ProjectsTo T (X i) v (ϖ i) := by
  sorry

end GroupOptimization.DeltaModularIP
