module

public import GroupOptimization.Statements.SchrijverSFM
public import GroupOptimization.Statements.TableauTests

@[expose] public section

namespace GroupOptimization.LaminarTrees

open Matrix
open GroupOptimization.Polyhedra (Mat Ternary TotallyUnimodular)
open GroupOptimization.StarRefinement (Bag Display SumTree Loopless DirectedTriangle CoherentStar)

variable {e k n : ℕ}

/-! ## Local data accompanying a StarRefinement tree -/

/-- Column `i : Fin e` is local occurrence `i`, including all virtual slots. -/
structure Block (e : ℕ) where
  rows : ℕ
  matrix : Mat ℤ rows e

/-- Graph displays need their signed TU matrix. A matrix display already
contains it and needs the map from its columns to the ten R10 labels. -/
def Supplement : Display e → Type
  | .graphic .. | .cographic .. => Block e
  | .matrix .. => Fin e → Fin 10

/-- The actual matrix supplied for a bag, in the coordinates of its display. -/
def block : (d : Display e) → Supplement d → Block e
  | .graphic .., B => B
  | .cographic .., B => B
  | .matrix r A, _ => ⟨r, A⟩

/-- On the full local ground, repeat the binary columns of BinaryMatroids's first
`[I | D]` model according to the emitted class map. Surjectivity retains all
ten classes, so choosing one index in each fibre gives the R10 bijection.
The local integer matrix records the signs of the parallel copies. -/
def ParallelR10 (M : Matroid (Fin e)) (cls : Fin e → Fin 10) : Prop :=
  let R := (BinaryMatroids.tableau BinaryMatroids.r10Block).map (fun z ↦ (z : ZMod 2))
  Function.Surjective cls ∧ BinaryMatroids.Represents (R.submatrix id cls) M

/-- Compare local integer vectors in the graph's own orientation. Every
incident triple must be a directed cycle in a graphic bag or an all-in or
all-out degree-three star in a cographic bag. A cographic graph must be
connected and loopless even when there are no triples. -/
def DisplaySpec (T : SumTree) (b : Bag) (M : Matroid (Fin b.edges)) :
    (d : Display b.edges) → Supplement d → Prop
  | .graphic _ G, B =>
    Loopless G ∧
    (∀ y : Fin b.edges → ℤ, B.matrix *ᵥ y = 0 ↔ G.incidence *ᵥ y = 0) ∧
    ∀ l ∈ T.links, l.incident b.id → l.keys.length = 3 →
      DirectedTriangle G (b.label ⁻¹' l.labels)
  | .cographic v H, B =>
    H.Connected ∧ Loopless H ∧
    (∀ y : Fin b.edges → ℤ, B.matrix *ᵥ y = 0 ↔
      ∃ p : Fin v → ℤ, ∀ i, y i = p (H.head i) - p (H.tail i)) ∧
    ∀ l ∈ T.links, l.incident b.id → l.keys.length = 3 →
      CoherentStar H (b.label ⁻¹' l.labels)
  | .matrix .., cls =>
    ParallelR10 M cls ∧ ∀ l ∈ T.links, l.incident b.id → l.keys.length ≤ 1

/-- The emitted TU matrix and display represent the same labelled matroid
on all occurrences. This matroid supplies each proper sum interface. -/
def BagSpec (T : SumTree) (b : Bag) (s : Supplement b.rep) : Prop :=
  let B := block b.rep s
  TotallyUnimodular B.matrix ∧
    ∃ M, SignedSums.RepresentsAll B.matrix M ∧ b.represents M ∧
      (∀ l ∈ T.links, l.incident b.id → StarRefinement.ProperEnd b M l) ∧ DisplaySpec T b M b.rep s

/-! ## Explicit output and uniform cost bounds -/

/-- One supplementary record per bag, indexed by its position in the output
list. Links refer to bag IDs, which can differ from the list positions. -/
structure Output where
  tree : SumTree
  extra : ∀ i : Fin tree.bags.length, Supplement (tree.bags.get i).rep

/-- The display tag and local column count are in the tree record. For a graph
append the row count and row-major matrix entries. For a matrix append one
class ID in `0,...,9` per local column, in increasing local index order. -/
def encodeExtra : (d : Display e) → Supplement d → List ℚ
  | .graphic .., B => (B.rows : ℚ) :: TreePaths.entries B.matrix
  | .cographic .., B => (B.rows : ℚ) :: TreePaths.entries B.matrix
  | .matrix .., cls => IntegerTape.idArray cls

/-- The self-delimiting StarRefinement tree gives the physical count, all bag labels,
signs and displays, and all links with ordered keys. The supplementary
records follow it in bag list order. The bit tag is empty. -/
def Output.encode (o : Output) (n : ℕ) : TreePaths.Output :=
  ([], o.tree.encode n ++ (List.ofFn fun i ↦
    encodeExtra (o.tree.bags.get i).rep (o.extra i)).flatten)

/-- Both size bounds count the final tree, with both ends of each virtual
key counted in the occurrence total. StarRefinement's `decomposes` requires proper
interfaces, disjoint virtual sets, one occurrence of each physical label,
laminarity, exact projection onto the integer kernel, and exactly the
binary cycles of the input column matroid. -/
def Output.Correct (o : Output) (A : Mat ℤ k n) : Prop :=
  o.tree.bags.length ≤ 18 * n ∧ o.tree.occurrences ≤ 70 * n ∧
    (∃ M, SignedSums.RepresentsAll A M ∧ o.tree.decomposes A M) ∧
    ∀ i, BagSpec o.tree (o.tree.bags.get i) (o.extra i)

/-! ## Observing calls in one closed IntegerTape execution -/

open GroupOptimization.TreePaths (Execution Holds)

/-- One choice of code for all bags and all inputs. The open SFM routine
uses SchrijverSFM's label 0 for a value computation and `coeff` for its checkpoint
bounds. The two network phases are those of TreePaths. Tape numbers below
`width` are local to a call. This fixed width covers the finitely many
tape names in the code and at least tapes 0 through 4 of SchrijverSFM. -/
structure Routines where
  width : ℕ
  sfm : IntegerTape.Code ℕ
  coeff : ℕ
  support : IntegerTape.Program
  signs : IntegerTape.Program
  refine : IntegerTape.Program

/-- Every local operand must lie in the call's workspace. -/
def Local (w : ℕ) : IntegerTape.Instr → Prop
  | .base (.literal i _) | .base (.ratMove i _) | .base (.bitMove i _)
  | .base (.bitRead i) | .base (.bitWrite i) | .base (.emitRat i) => i < w
  | .base (.copy i j) | .base (.compare _ i j) => i < w ∧ j < w
  | .base (.field _ i j k) => i < w ∧ j < w ∧ k < w
  | .divmod i j k l => i < w ∧ j < w ∧ k < w ∧ l < w
  | .base .ask => False
  | _ => True

/-- IntegerTape emission is append-only. Capture private emissions on the two
tapes numbered `w`, leaving the public output for the final tree. -/
def capture (w : ℕ) : IntegerTape.Instr → IntegerTape.Instr
  | .base .emitTag => .base (.bitWrite w)
  | .base (.emitRat i) => .base (.copy w i)
  | op => op

/-- The local store `s` at a call checkpoint is visible in the actual
store `z`, including head positions and both output cursors. -/
def Frame (w : ℕ) (s z : IntegerTape.Store) : Prop :=
  s.flag = z.flag ∧ s.queryRev = z.queryRev ∧
  (∀ i < w, s.rat i = z.rat i ∧ s.bit i = z.bit i) ∧
  (z.bit w).pos = s.result.1.length ∧ (z.rat w).pos = s.result.2.length ∧
  (∀ i : Fin s.result.1.length, (z.bit w).cell i.val = s.result.1[i]) ∧
  Holds z w s.result.2

/-- Embed the local run between event counts `lo` and `hi` of `E`. At every
reachable local prefix the tapes coincide and each pending primitive is
actually executed there, with emissions redirected. Extra steps for
movement, bookkeeping and implementing value calls count against the
outer budget. In particular SchrijverSFM's mask before a call and its exact reply
afterwards occur on these tapes of the closed program. -/
def Subrun {ι : Type} (E : Execution) (w lo hi : ℕ) (calls : IntegerTape.Calls ι)
    (p : IntegerTape.Code ι) (start : IntegerTape.Store) (t : IntegerTape.Trace) (halt : IntegerTape.Store) : Prop :=
  IntegerTape.Runs none calls p start t halt ∧ hi ≤ E.trace.length ∧
  ∃ clock : ℕ → ℕ, StrictMono clock ∧ lo ≤ clock 0 ∧ clock t.length = hi ∧
    ∀ j ≤ t.length, ∀ k s, IntegerTape.Reach none calls [some p] start (t.take j) k s →
      ∃ stack z, IntegerTape.Reach none IntegerTape.noCalls [some E.prog] E.start
        (E.trace.take (clock j)) stack z ∧ Frame w s z ∧
        ∀ op rest, k = some (.op op) :: rest →
          Local w op ∧ ∃ tail, stack = some (.op (capture w op)) :: tail

/-- A branch at event count `j` tests the specified truth value. -/
def Branch (E : Execution) (j : ℕ) (test : Prop) : Prop :=
  j < E.trace.length ∧ ∃ yes no rest z,
    IntegerTape.Reach none IntegerTape.noCalls [some E.prog] E.start (E.trace.take j)
      (some (.branch yes no) :: rest) z ∧ (z.flag = true ↔ test)

/-- A comparison followed immediately by the decision. The record on
rational tape `w+3` identifies the candidate being tested. -/
def Compare (E : Execution) (w lo hi : ℕ) (data : List ℚ) (a b : ℚ) (test : Prop) : Prop :=
  ∃ j, lo ≤ j ∧ j + 1 < hi ∧
    E.Does j (.compare .eq (w + 1) (w + 2)) (fun z ↦
      Holds z (w + 3) data ∧ (z.rat (w + 1)).read = a ∧ (z.rat (w + 2)).read = b) ∧
    Branch E (j + 1) test

/-! ## Anchored submodular minimization -/

open GroupOptimization.BinaryMatroids (rank connectivity)

variable {a f : ℕ}

/-- A surjective atom numbering. Precisely the local occurrences of each
incident three-key link are grouped. All other occurrences are singletons. -/
def Atoms (b : Bag) (ls : List StarRefinement.Link) (atom : Fin b.edges → Fin a) : Prop :=
  Function.Surjective atom ∧ ∀ i j, atom i = atom j ↔ i = j ∨
    ∃ l ∈ ls, l.incident b.id ∧ l.keys.length = 3 ∧
      b.label i ∈ l.labels ∧ b.label j ∈ l.labels

structure Anchors (a : ℕ) where
  left : Finset (Fin a)
  right : Finset (Fin a)

/-- The parameter `h = 0,1,2` is connectivity, one less than the sum order.
At zero use one atom each, even for loops. At one and two require at most
two and four atoms respectively, spanning at least that rank on each side. -/
def Eligible (M : Matroid (Fin e)) (atom : Fin e → Fin a) (h : ℕ) (p : Anchors a) : Prop :=
  let side := fun D : Finset (Fin a) ↦
    if h = 0 then D.card = 1 else D.card ≤ 2 * h ∧ 2 * h ≤ rank M (atom ⁻¹' ↑D)
  Disjoint p.left p.right ∧ side p.left ∧ side p.right

/-- Include every left anchor, exclude every right anchor and select the
indicated free atoms. The mask in the SFM caller is indexed by `Fin f`. -/
def shore (atom : Fin e → Fin a) (p : Anchors a) (free : Fin f ↪ Fin a)
    (D : Finset (Fin f)) : Set (Fin e) :=
  atom ⁻¹' (↑p.left ∪ free '' (D : Set (Fin f)))

open scoped Classical in
/-- A zero/one array in increasing index order, used for atom sets,
local shores and retained representatives. -/
noncomputable def mask (X : Set (Fin e)) : List ℚ :=
  List.ofFn fun i ↦ if i ∈ X then 1 else 0

/-- One anchored trial, including the atom and anchor arrays, the ordering
of *all* free atoms, SchrijverSFM's Schrijver iterations and the actual comparison.
SchrijverSFM normalizes by subtracting the empty-set value. Each atom has size at
most three, so the left shore has at most `3 * (4 + f)` elements. The
coefficient 12 also covers `f = 0`. -/
def Trial (r : Routines) (E : Execution) (M : Matroid (Fin e)) (atom : Fin e → Fin a)
    (h lo hi : ℕ) (p : Anchors a) (X : Set (Fin e)) : Prop :=
  Eligible M atom h p ∧
  ∃ (f : ℕ) (free : Fin f ↪ Fin a),
    Set.range free = (↑p.left ∪ ↑p.right)ᶜ ∧
    E.At lo (fun z ↦ Holds z (r.width + 3)
      ([(h : ℚ), (a : ℚ)] ++ IntegerTape.idArray atom ++ mask (p.left : Set (Fin a)) ++
        mask (p.right : Set (Fin a)) ++ ((f : ℚ) :: IntegerTape.idArray free))) ∧
    let F : SchrijverSFM.IntegralOracle f := fun D ↦ connectivity M (shore atom p free D)
    let g := SchrijverSFM.values F
    SchrijverSFM.Submodular g ∧ SchrijverSFM.LinearlyBounded 12 F ∧
    ∃ t z D stop, Subrun E r.width lo stop (SchrijverSFM.valueCall g) r.sfm
        (IntegerTape.initial [f] []) t z ∧
      SchrijverSFM.Checkpoints r.sfm g t D r.coeff 12 ∧
      z.result = (List.ofFn (fun i : Fin f ↦ decide (i ∈ D)), []) ∧
      (∀ Y, F D ≤ F Y) ∧ X = shore atom p free D ∧
      Compare E r.width stop hi (mask X) (connectivity M X) h (connectivity M X = h)

/-- In execution order, visit distinct eligible pairs until the first hit.
Failure requires every eligible pair, including when the family is empty.
The successful shore is the one read from that trial's returned mask. -/
def Search (r : Routines) (E : Execution) (M : Matroid (Fin e)) (atom : Fin e → Fin a)
    (h lo hi : ℕ) (answer : Option (Set (Fin e))) : Prop :=
  ∃ (m : ℕ) (pair : Fin m → Anchors a) (cut : Fin m → Set (Fin e))
      (time : Fin (m + 1) → ℕ),
    Function.Injective pair ∧ StrictMono time ∧ lo ≤ time 0 ∧ time (Fin.last m) ≤ hi ∧
    (∀ i, Trial r E M atom h (time i.castSucc) (time i.succ) (pair i) (cut i)) ∧
    match answer with
    | none => (∀ p, Eligible M atom h p → p ∈ Set.range pair) ∧
        ∀ i, connectivity M (cut i) ≠ h
    | some X => ∃ i : Fin m, i.val + 1 = m ∧ cut i = X ∧ connectivity M X = h ∧
        ∀ j < i, connectivity M (cut j) ≠ h

/-! ## Basic-bag tests -/

/-- TreePaths's two phases run in order with exactly their prescribed handoff.
For this use only the decision is needed on rejection. On acceptance the
continuation receives the actual labelled tree and chord endpoints. -/
def NetworkTest {m : ℕ} (r : Routines) (E : Execution) (lo hi : ℕ) (B : Mat ℤ e m)
    (yes : TreePaths.TreeEdges e → TreePaths.ColumnPairs e m → Prop) (no : Prop) : Prop :=
  ∃ t mid u halt handoff stop j,
    Subrun E r.width lo handoff IntegerTape.noCalls r.support (TreePaths.input B) t mid ∧
    Subrun E r.width handoff stop IntegerTape.noCalls r.signs mid u halt ∧
    TreePaths.PhaseResult B r.support r.signs t u mid halt.result ∧
    stop ≤ j ∧ j + 1 < hi ∧
    E.Throughout stop j (fun z ↦ (z.bit r.width).cell 0 = halt.result.1.headD false) ∧
    E.Does j (.bitRead r.width) (fun z ↦ (z.bit r.width).pos = 0) ∧
    Branch E (j + 1) (halt.result.1 = [true]) ∧
    ((∃ T P, halt.result = ([true], TreePaths.endpoints T P) ∧ T.Tree ∧
        Polyhedra.pathMatrix T P = B ∧ yes T P) ∨
      (halt.result = TreePaths.rejected ∧ ¬ TreePaths.Realizable B ∧ no))

/-- A rank-five basis list indexed by subsets of the ten model labels.
For the candidate list `p` maps model labels to retained local columns.
The representatives span the bag, so their bases are full bag bases. -/
def bases {α : Type} (M : Matroid α) (p : Fin 10 → α) : Set (Finset (Fin 10)) :=
  {D | D.card = 5 ∧ M.IsBase (p '' (D : Set (Fin 10)))}

open scoped Classical in
/-- Bit `∑ i ∈ D, 2^i` is the membership bit for `D`. A single integer
of at most 1024 bits packs the whole list for the equality comparison. -/
noncomputable def basisWord (L : Set (Finset (Fin 10))) : ℚ :=
  ∑ D : Finset (Fin 10), if D ∈ L then (2 : ℚ) ^ (∑ i ∈ D, (2 : ℕ) ^ i.val) else 0

/-- After two network rejections keep one column per parallel class.
At ten representatives and rank five compare the basis lists for *every*
bijection with BinaryMatroids's first binary R10. A successful bijection labels the
representatives, and the class map extends it to the entire bag. -/
def R10Test (r : Routines) (E : Execution) (lo hi : ℕ) (M : Matroid (Fin e))
    (answer : Option (Fin e → Fin 10)) : Prop :=
  ∃ (S : Set (Fin e)) (j : ℕ), TableauTests.Representatives M S ∧ lo ≤ j ∧ j < hi ∧
    E.At j (fun z ↦ Holds z (r.width + 3) ([(S.ncard : ℚ), (rank M S : ℚ)] ++ mask S)) ∧
    if S.ncard = 10 ∧ rank M S = 5 then
      ∃ R, BinaryMatroids.IsR10 R ∧
        let bij := fun p : Fin 10 → Fin e ↦ Function.Injective p ∧ Set.range p = S
        let model := bases R id
        (∀ p, bij p → Compare E r.width (j + 1) hi (IntegerTape.idArray p)
          (basisWord (bases M p)) (basisWord model) (bases M p = model)) ∧
        match answer with
        | none => ∀ p, bij p → bases M p ≠ model
        | some cls => ParallelR10 M cls ∧
            ∃ p, bij p ∧ bases M p = model ∧ ∀ i, cls (p i) = i
    else answer = none

/-! ## Pending bags and dispatch -/

/-- The current local order has `r` basis elements followed by `s`
nonbasis elements. The two arrays transport all occurrences, including
inherited slots, into this order. Rank zero uses the empty row block. -/
structure Node where
  id : ℕ
  r : ℕ
  s : ℕ
  B : Mat ℤ r s
  label : Fin (r + s) → ℕ
  neg : Fin (r + s) → Bool

abbrev Node.size (b : Node) := b.r + b.s

def Node.display (b : Node) (d : Display b.size) : Bag :=
  ⟨b.id, b.size, d, b.label, b.neg⟩

def Node.bag (b : Node) : Bag :=
  b.display (.matrix b.r (BinaryMatroids.tableau b.B))

/-- The exceptional bag survives refinement unchanged. Its actual output
record must give the class map selected by the successful bijection. -/
def Output.HasClasses (o : Output) (b : Node) (cls : Fin b.size → Fin 10) : Prop :=
  ∃ i, o.tree.bags.get i = b.bag ∧
    encodeExtra (o.tree.bags.get i).rep (o.extra i) = IntegerTape.idArray cls

/-- Basic dispatch after both lower-order searches have failed. The
singleton loop gets a cographic edge and the coloop a graphic edge.
Otherwise test `B` first, then `-Bᵀ` only on rejection. In the dual
answer the chords precede the tree in primal order. Only a failed R10
test after two rejections can return `none` and permit a three-split. -/
def Dispatch (r : Routines) (E : Execution) (o : Output) (lo hi : ℕ)
    (b : Node) (M : Matroid (Fin b.size)) (answer : Option Bag) : Prop :=
  (b.size = 1 ∧ lo ≤ hi ∧ ∃ G : StarRefinement.Graph 2 b.size, Loopless G ∧
    ((b.r = 0 ∧ answer = some (b.display (.cographic 2 G))) ∨
     (b.r = 1 ∧ answer = some (b.display (.graphic 2 G))))) ∨
  (2 ≤ b.size ∧ ∃ mid ≤ hi, NetworkTest r E lo mid b.B
    (fun T P ↦ TableauTests.GraphicDisplay b.B M T P ∧
      answer = some (b.display (.graphic _ (TableauTests.appendGraph T P))))
    (∃ last ≤ hi, NetworkTest r E mid last (-b.B.transpose)
      (fun T P ↦ TableauTests.CographicDisplay b.B M T P ∧
        answer = some (b.display (.cographic _ (TableauTests.appendGraph P T))))
      (∃ result, R10Test r E last hi M result ∧
        match result with
        | none => answer = none
        | some cls => answer = some b.bag ∧ o.HasClasses b cls)))

/-- The pending list is a work stack, with the current bag first. Closed
bags retain the exact display returned by dispatch. -/
structure Stage where
  pending : List Node
  closed : List Bag
  links : List StarRefinement.Link

def Stage.tree (w : Stage) : SumTree :=
  ⟨w.pending.map Node.bag ++ w.closed, w.links⟩

/-- Pending count followed by the full tree, with pending tableaux first.
This also distinguishes a pending matrix from a finished R10 bag. -/
def Stage.Seen (w : Stage) (r : Routines) (E : Execution) (n j : ℕ) : Prop :=
  E.At j fun z ↦ Holds z (r.width + 4) ((w.pending.length : ℚ) :: w.tree.encode n)

open scoped Classical in
/-- Keep the entire shore in its old signed coordinates and add just
the fresh slots. A fresh triple is positive in each local kernel. -/
def Child (b c : Node) (X : Set (Fin b.size)) (l : StarRefinement.Link) (neg : Bool) : Prop :=
  c.size < b.size ∧ c.bag.labels = b.label '' X ∪ l.labels ∧
  (∀ i ∈ X, ∃ j, c.label j = b.label i ∧ c.neg j = b.neg i) ∧
  (∀ j, c.label j ∈ l.labels → c.neg j = neg) ∧
  (l.keys.length = 3 →
    BinaryMatroids.tableau c.B *ᵥ (c.label ⁻¹' l.labels).indicator (fun _ ↦ (1 : ℤ)) = 0)

/-- Replace the current bag by the two normalized factors of this cut.
StarRefinement.Patch reroutes the old ends and requires exact integer and binary
gluing on the exposed labels. The two new ends use opposite signs on
the same ordered keys. Empty links can be routed to either child. -/
def Split (n h : ℕ) (w u : Stage) (b : Node) (rest : List Node)
    (X : Set (Fin b.size)) : Prop :=
  ∃ (left right : Node) (l : StarRefinement.Link),
    u.pending = left :: right :: rest ∧ u.closed = w.closed ∧
    l.left = left.id ∧ l.right = right.id ∧ l.keys.length = (if h = 2 then 3 else h) ∧
    Child b left X l false ∧ Child b right Xᶜ l true ∧
    StarRefinement.Patch n w.tree u.tree [b.bag] [left.bag, right.bag] [] [l]

/-! ## Construction on the charged trace -/

/-- One visit, in the order zero, one, basic dispatch, two. A successful
trial dictates the next split. Dispatch success instead moves the head
to the closed list, with no change to the links. -/
def Visit (r : Routines) (E : Execution) (o : Output) (n lo hi : ℕ) (w u : Stage) : Prop :=
  ∃ (b : Node) (rest : List Node) (M : Matroid (Fin b.size))
      (a : ℕ) (atom : Fin b.size → Fin a),
    w.pending = b :: rest ∧ TotallyUnimodular (BinaryMatroids.tableau b.B) ∧
    SignedSums.RepresentsAll (BinaryMatroids.tableau b.B) M ∧ Atoms b.bag w.links atom ∧
    let scan := Search r E M atom
    let split := fun h X ↦ BinaryMatroids.IsExactSeparation (h + 1) M X ∧ Split n h w u b rest X
    (∃ X, scan 0 lo hi (some X) ∧ split 0 X) ∨
    (∃ i, scan 0 lo i none ∧
      ((∃ X, scan 1 i hi (some X) ∧ split 1 X) ∨
       (∃ j, scan 1 i j none ∧ TableauTests.Reduced M ∧
         ((∃ d, Dispatch r E o j hi b M (some d) ∧ u = ⟨rest, d :: w.closed, w.links⟩) ∨
          (∃ k X, Dispatch r E o j k b M none ∧ scan 2 k hi (some X) ∧ split 2 X)))))

/-- Feed the entire completed tree to StarRefinement. Its refinement history uses
prefixes of this embedded run, and its exact returned tree is the tree
in the public answer. All public emission follows this call. -/
def Refine (r : Routines) (E : Execution) (n lo : ℕ) (T U : SumTree) : Prop :=
  let data := T.encode n
  let start := IntegerTape.initial [data.length] [data]
  T.inputPromise ∧ ∃ t z stop,
    Subrun E r.width lo stop IntegerTape.noCalls r.refine start t z ∧
    z.result = ([], U.encode n) ∧
    StarRefinement.Refinement n T U (StarRefinement.Checkpoint n r.refine start t) ∧
    E.At stop (fun actual ↦ actual.result = ([], []))

/-- Start with one normalized tableau on the input labels. The one-bag
decomposition fixes its full labelled kernel, including the signs. The
successive trees are proper and visible on tape at strictly increasing
times. Only a tree with no pending bag can enter refinement. -/
def Construction (r : Routines) (E : Execution) (A : Mat ℤ k n) (o : Output) : Prop :=
  ∃ (M : Matroid (Fin n)) (root : Node) (m : ℕ) (w : Fin (m + 1) → Stage)
      (time : Fin (m + 1) → ℕ),
    SignedSums.RepresentsAll A M ∧ root.size = n ∧ w 0 = ⟨[root], [], []⟩ ∧ StrictMono time ∧
    (∀ i, (w i).Seen r E n (time i) ∧ (w i).tree.decomposes A M) ∧
    (∀ i : Fin m, Visit r E o n (time i.castSucc) (time i.succ) (w i.castSucc) (w i.succ)) ∧
    let last := Fin.last m
    (w last).pending = [] ∧ Refine r E n (time last) (w last).tree o.tree ∧
    o.tree.decomposes A M

def Statement : Prop :=
  ∃ (prog : IntegerTape.Program) (binary : TreePaths.BitMachine) (r : Routines) (C d : ℕ),
    IntegerTape.OracleFree prog ∧ 5 ≤ r.width ∧
    IntegerTape.OracleFree r.support ∧ IntegerTape.OracleFree r.signs ∧ IntegerTape.OracleFree r.refine ∧
    ∀ (k n : ℕ) (A : Mat ℤ k n), 1 ≤ n → (∀ i j, Ternary (A i j)) → TotallyUnimodular A →
      let bound := C * (1 + k + n) ^ d
      ∃ (o : Output) (t : IntegerTape.Trace) (z : IntegerTape.Store), o.Correct A ∧
        IntegerTape.Executes prog (TreePaths.input A) t z ∧ IntegerTape.Within (TreePaths.input A) t bound bound ∧
        z.result = o.encode n ∧ Construction r ⟨prog, TreePaths.input A, t⟩ A o ∧
        binary.returns (TreePaths.inputBits A) (TreePaths.outputBits (o.encode n)) bound

end GroupOptimization.LaminarTrees
