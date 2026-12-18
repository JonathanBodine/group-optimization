module

public import GroupOptimization.Statements.IntegerTape
public import GroupOptimization.Statements.Polyhedra

/-!
# TreePaths. Recognition of labelled signed tree-path matrices

Rows `Fin r` label the tree edges. Columns `Fin s` label ordered pairs of vertices in
`Fin (r+1)`, including loops and repeated pairs. Labels start at zero. A positive entry
means traversal from the tail of the row edge to its head on the path from the column's
tail to its head. No total-unimodularity promise is part of the input.

The support recursion below uses subsets of the original row labels and keeps every
column. Temporary vertex names are taken in the final vertex set, with unused names
available in a recursive call. The sign phase takes the actual support model produced
by the first phase. The public algorithm returns endpoints on YES and a replayable
record of the two phases on NO.
-/

@[expose] public section
noncomputable section

namespace GroupOptimization.TreePaths

open scoped Classical
open Turing.MultiTapeTM

variable {r s : ℕ}

abbrev Rows (r : ℕ) := Finset (Fin r)
abbrev TreeEdges (r : ℕ) := Polyhedra.Digraph (r + 1) r
abbrev ColumnPairs (r s : ℕ) := Polyhedra.Digraph (r + 1) s

/-- The quantifiers over endpoint arrays keep the input order and multiplicity. -/
def Realizable (M : Polyhedra.Mat ℤ r s) : Prop :=
  ∃ (T : TreeEdges r) (P : ColumnPairs r s), T.Tree ∧ Polyhedra.pathMatrix T P = M

/-! ## Observations of one charged execution -/

structure Execution where
  prog : IntegerTape.Program
  start : IntegerTape.Store
  trace : IntegerTape.Trace

/-- Time n means just after n events of this phase. The closed code and initial
store determine the stack and store at each such prefix. -/
def Execution.At (e : Execution) (n : ℕ) (test : IntegerTape.Store → Prop) : Prop :=
  n ≤ e.trace.length ∧ ∃ k z,
    IntegerTape.Reach none IntegerTape.noCalls [some e.prog] e.start (e.trace.take n) k z ∧ test z

/-- The pending primitive at time n actually takes the next step. An event alone
would not identify the instruction's source and destination tapes. -/
def Execution.Does (e : Execution) (n : ℕ) (op : RationalTape.Instr) (pre : IntegerTape.Store → Prop) : Prop :=
  n < e.trace.length ∧ ∃ k z,
    IntegerTape.Reach none IntegerTape.noCalls [some e.prog] e.start (e.trace.take n)
      (some (.op (.base op)) :: k) z ∧ pre z

def Execution.Throughout (e : Execution) (a b : ℕ) (test : IntegerTape.Store → Prop) : Prop :=
  ∀ n, a ≤ n → n ≤ b → e.At n test

def Holds (z : IntegerTape.Store) (tape : ℕ) (xs : List ℚ) : Prop :=
  ∀ i : Fin xs.length, (z.rat tape).cell i.val = xs[i]

/-! ## Recursive recovery of the support -/

/-- The star case includes the empty family of columns and the empty family of rows. -/
def SmallSupports (M : Polyhedra.Mat ℤ r s) (R : Rows r) : Prop :=
  ∀ j, (R.filter fun i ↦ M i j ≠ 0).card ≤ 2

/-- Two distinct remaining rows are adjacent in G_h when a column containing both
omits h. Rows outside the call cannot occur even as interior vertices of a walk. -/
def GhAdj (M : Polyhedra.Mat ℤ r s) (R : Rows r) (h i k : Fin r) : Prop :=
  i ∈ R.erase h ∧ k ∈ R.erase h ∧ i ≠ k ∧
    ∃ j, M h j = 0 ∧ M i j ≠ 0 ∧ M k j ≠ 0

/-- Connected components of G_h, including singleton isolated rows, as distinct
nonempty sets of original labels. -/
def components (M : Polyhedra.Mat ℤ r s) (R : Rows r) (h : Fin r) : Finset (Rows r) :=
  let rest := R.erase h
  rest.image fun i ↦ rest.filter fun k ↦ Relation.EqvGen (GhAdj M R h) i k

def Pivot (M : Polyhedra.Mat ℤ r s) (R : Rows r) (h : Fin r) : Prop :=
  h ∈ R ∧ 2 ≤ (components M R h).card

/-- U_C consists of the columns meeting both h and C. -/
def through (M : Polyhedra.Mat ℤ r s) (h : Fin r) (C : Rows r) : Set (Fin s) :=
  {j | M h j ≠ 0 ∧ ∃ i ∈ C, M i j ≠ 0}

/-- A ≺ C when one row of C distinguishes two columns of U_A. All columns of U_A
already contain h, so testing row i here tests membership in W_i. -/
def Precedes (M : Polyhedra.Mat ℤ r s) (h : Fin r) (A C : Rows r) : Prop :=
  A ≠ C ∧ ∃ i ∈ C, (∃ j ∈ through M h A, M i j ≠ 0) ∧
                        ∃ j ∈ through M h A, M i j = 0

/-- H has an edge precisely for mutual precedence. Its two colours designate the
two endpoints of h to which the component trees will be attached. -/
def TwoColours (M : Polyhedra.Mat ℤ r s) (h : Fin r) (cs : Finset (Rows r))
    (colour : Rows r → Bool) : Prop :=
  ∀ A ∈ cs, ∀ C ∈ cs, Precedes M h A C → Precedes M h C A → colour A ≠ colour C

def AssemblyOrder (M : Polyhedra.Mat ℤ r s) (h : Fin r) (cs : Finset (Rows r))
    (colour : Rows r → Bool) (rank : Rows r → ℕ) : Prop :=
  Set.InjOn rank (cs : Set (Rows r)) ∧
    ∀ A ∈ cs, ∀ C ∈ cs, colour A = colour C → Precedes M h A C → rank A < rank C

/-- An edge for each row in R joins the centre to a different leaf. -/
def Star (T : TreeEdges r) (R : Rows r) : Prop :=
  ∃ (centre : Fin (r + 1)) (leaf : Fin r → Fin (r + 1)), Set.InjOn leaf R ∧
    ∀ i ∈ R, leaf i ≠ centre ∧
      ((T.tail i = centre ∧ T.head i = leaf i) ∨ (T.head i = centre ∧ T.tail i = leaf i))

def vertices (T : TreeEdges r) (R : Rows r) : Set (Fin (r + 1)) :=
  {v | ∃ i ∈ R, T.tail i = v ∨ T.head i = v}

def sideRoot (T : TreeEdges r) (h : Fin r) (c : Bool) : Fin (r + 1) :=
  if c then T.head h else T.tail h

def sideRows (cs : Finset (Rows r)) (colour : Rows r → Bool) (c : Bool) : Rows r :=
  (cs.filter fun A ↦ colour A = c).biUnion id

/-- Joining the two assembled sides identifies only their copies of h. Their
off-edge trees, each including its root even for an empty class, are disjoint. -/
def OppositeSides (T : TreeEdges r) (h : Fin r) (cs : Finset (Rows r))
    (colour : Rows r → Bool) : Prop :=
  Disjoint (insert (T.tail h) (vertices T (sideRows cs colour false)))
    (insert (T.head h) (vertices T (sideRows cs colour true)))

/-- In final vertex names, the incoming off-edge subtree meets the preceding tree
at exactly w. For each column in U_C, deletion of an earlier edge separates the
root from w precisely when that edge occurs in the column. Thus w is the common
far endpoint of its old paths from the distinguished leaf across h. -/
def AttachesAt (M : Polyhedra.Mat ℤ r s) (T : TreeEdges r) (h : Fin r)
    (cs : Finset (Rows r)) (colour : Rows r → Bool) (rank : Rows r → ℕ)
    (C : Rows r) (w : Fin (r + 1)) : Prop :=
  let earlier := (cs.filter fun A ↦ colour A = colour C ∧ rank A < rank C).biUnion id
  let root := sideRoot T h (colour C)
  vertices T C ∩ insert root (vertices T earlier) = {w} ∧
    (through M h C = ∅ → w = root) ∧
    ∀ j ∈ through M h C, ∀ i ∈ earlier,
      M i j ≠ 0 ↔ ¬ T.joined {e | e ∈ earlier ∧ e ≠ i} root w

/-- The incoming tree retains the labelled edges of C. Before gluing, its copy of h
runs from a distinguished leaf to w. Deleting that leaf and h leaves the piece attached
at w. Outside C ∪ {h} the entries of this endpoint table are immaterial. -/
def childTree (T : TreeEdges r) (h : Fin r) (c : Bool) (w : Fin (r + 1)) : TreeEdges r :=
  ⟨Function.update T.tail h (sideRoot T h (!c)), Function.update T.head h w⟩

def mask (R : Rows r) : List ℚ := List.ofFn fun i ↦ if i ∈ R then 1 else 0

/-- Zero-based tail and head arrays, with -1 outside the active rows. -/
def piece (T : TreeEdges r) (R : Rows r) : List ℚ :=
  (List.ofFn fun i ↦ if i ∈ R then ((T.tail i).val : ℚ) else -1) ++
  (List.ofFn fun i ↦ if i ∈ R then ((T.head i).val : ℚ) else -1)

/-- Tape 3 holds the current stage, call mask and stage data, starting at cell zero.
Stages 1–3 are partition, colouring and attachment. Stages 4 and 5 return a star
and an assembled tree. Stages 6–8 return the three kinds of support failure. -/
def Frame (e : Execution) (n : ℕ) (R : Rows r) (stage : ℕ) (data : List ℚ) : Prop :=
  e.At n fun z ↦ Holds z 3 ((stage : ℚ) :: (mask R ++ data))

/-- The candidate pivot, number of components, component masks and row-major
precedence matrix in that same enumeration. Its mutual pairs give H. -/
def PartitionAt (M : Polyhedra.Mat ℤ r s) (e : Execution) (n : ℕ) (R : Rows r) (h : Fin r)
    (cs : List (Rows r)) : Prop :=
  cs.Nodup ∧ cs.toFinset = components M R h ∧
    Frame e n R 1 ([(h.val : ℚ), (cs.length : ℚ)] ++ cs.flatMap mask ++
      cs.flatMap fun A ↦ cs.map fun C ↦ if Precedes M h A C then 1 else 0)

def ColouredAt (e : Execution) (n : ℕ) (R : Rows r) (h : Fin r) (cs : List (Rows r))
    (c : Rows r → Bool) : Prop :=
  Frame e n R 2 ([(h.val : ℚ), (cs.length : ℚ)] ++ cs.flatMap mask ++
    cs.map fun C ↦ if c C then 1 else 0)

/-- After attaching C at w, the working tree on its side contains exactly the
pivot and components through C in the actual order of attachment. -/
def AttachedAt (e : Execution) (R : Rows r) (T : TreeEdges r) (h : Fin r)
    (cs : Finset (Rows r)) (c : Rows r → Bool) (time : Rows r → ℕ)
    (C : Rows r) (w : Fin (r + 1)) : Prop :=
  let placed := (cs.filter fun A ↦ c A = c C ∧ time A ≤ time C).biUnion id
  Frame e (time C) R 3 ([(h.val : ℚ), (w.val : ℚ)] ++ mask C ++ piece T (insert h placed))

/-- A recursive call occupies (lo, hi] in the support trace. The selected partition
and colouring precede the child calls. Successful siblings have disjoint intervals
and all finish before assembly. The attachment times themselves rank the components.
A failed child can stop the recursion early. -/
inductive SupportRun (M : Polyhedra.Mat ℤ r s) (e : Execution) :
    ℕ → ℕ → Rows r → Option (TreeEdges r) → Prop where
  | star {lo hi R T} : SmallSupports M R → Star T R →
      lo < hi → Frame e hi R 4 (piece T R) → SupportRun M e lo hi R (some T)
  | noPivot {lo hi R} : ¬ SmallSupports M R → (∀ h, ¬ Pivot M R h) →
      (∀ h ∈ R, ∃ n cs, lo < n ∧ n < hi ∧ PartitionAt M e n R h cs) →
      lo < hi → Frame e hi R 6 [] → SupportRun M e lo hi R none
  | noColour {lo hi R h p cs} : ¬ SmallSupports M R → Pivot M R h →
      (¬ ∃ c, TwoColours M h (components M R h) c) →
      lo < p → PartitionAt M e p R h cs → p < hi → Frame e hi R 7 [h.val] →
      SupportRun M e lo hi R none
  | childFailed {lo hi R h C c p q cs stop} : ¬ SmallSupports M R → Pivot M R h →
      TwoColours M h (components M R h) c → C ∈ components M R h →
      lo < p → PartitionAt M e p R h cs → p < q → ColouredAt e q R h cs c →
      SupportRun M e q stop (insert h C) none → stop < hi →
      Frame e hi R 8 ([(h.val : ℚ)] ++ mask C) → SupportRun M e lo hi R none
  | assemble {lo hi R T h c p q cs} (attach : Rows r → Fin (r + 1))
      (first last time : Rows r → ℕ) : ¬ SmallSupports M R → Pivot M R h →
      TwoColours M h (components M R h) c →
      lo < p → PartitionAt M e p R h cs → p < q → ColouredAt e q R h cs c →
      AssemblyOrder M h (components M R h) c time →
      OppositeSides T h (components M R h) c →
      (∀ A ∈ components M R h, ∀ C ∈ components M R h,
        last A < time C ∧ (A ≠ C → last A ≤ first C ∨ last C ≤ first A)) →
      (∀ C ∈ components M R h, q ≤ first C ∧ time C < hi ∧
        AttachesAt M T h (components M R h) c time C (attach C) ∧
        AttachedAt e R T h (components M R h) c time C (attach C)) →
      (∀ C ∈ components M R h,
        SupportRun M e (first C) (last C) (insert h C) (some (childTree T h (c C) (attach C)))) →
      Frame e hi R 5 (piece T R) → SupportRun M e lo hi R (some T)

/-! ## Sign recovery on the row-column bipartite graph -/

/-- An ordered path for each support column. Zero columns have equal endpoints. -/
def ModelsSupport (M : Polyhedra.Mat ℤ r s) (T : TreeEdges r) (P : ColumnPairs r s) : Prop :=
  T.Tree ∧ (∀ i j, Polyhedra.pathMatrix T P i j ≠ 0 ↔ M i j ≠ 0) ∧
    ∀ j, (∀ i, M i j = 0) → P.tail j = P.head j

def flipSign (reverse : Bool) : ℤ := if reverse then -1 else 1

abbrev SignVertex (r s : ℕ) := Fin r ⊕ Fin s

/-- The edge label MᵢⱼNᵢⱼ is the same in both traversal directions. On a support
model the label is zero precisely for a missing edge. -/
def edgeSign (M N : Polyhedra.Mat ℤ r s) : SignVertex r s → SignVertex r s → ℤ
  | .inl i, .inr j | .inr j, .inl i => M i j * N i j
  | _, _ => 0

/-- Tape 4 holds rows followed by columns. Zero means unlabelled. -/
def slot : SignVertex r s → ℕ
  | .inl i => i.val
  | .inr j => r + j.val

def Labels (f : SignVertex r s → Option Bool) (z : IntegerTape.Store) : Prop :=
  ∀ v, (z.rat 4).cell (slot v) = ((f v).map flipSign).getD 0

/-- Predict the label at v from the label x at u. Multiply the corresponding
entries of M and the path matrix on tapes 1 and 3, then multiply by the source
label on tape 4. Cell zero of tape 5 retains each product until its use at the
next multiplication or the destination instruction at time use. -/
def Predict (M N : Polyhedra.Mat ℤ r s) (e : Execution) (lo use : ℕ)
    (u v : SignVertex r s) (x : Bool) : Prop :=
  ∃ (i : Fin r) (j : Fin s) (p q : ℕ),
    ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
    lo ≤ p ∧ p < q ∧ q < use ∧
    e.Does p (.field .mul 5 1 3) (fun z ↦
      (z.rat 1).pos = i.val * s + j.val ∧ (z.rat 3).pos = i.val * s + j.val ∧
      (z.rat 5).pos = 0) ∧
    e.Throughout (p + 1) q (fun z ↦ (z.rat 5).cell 0 = edgeSign M N u v) ∧
    e.Does q (.field .mul 5 5 4) (fun z ↦ (z.rat 5).pos = 0 ∧ (z.rat 4).pos = slot u) ∧
    e.Throughout (q + 1) use (fun z ↦ (z.rat 5).cell 0 = (edgeSign M N u v * flipSign x : ℤ))

/-- Each seed and extension is a write to a fresh slot in the sign execution.
Between writes the whole assignment persists. A conflict can stop the search
before it labels every component. -/
inductive SignSearch (M N : Polyhedra.Mat ℤ r s) (e : Execution) (ready : ℕ) :
    ℕ → (SignVertex r s → Option Bool) → Prop where
  | start : e.At ready (Labels (r := r) (s := s) fun _ ↦ none) →
      SignSearch M N e ready ready (fun _ ↦ none)
  | seed {a b f v} : SignSearch M N e ready a f →
      (∀ u, Relation.EqvGen (fun p q ↦ edgeSign M N p q ≠ 0) v u → f u = none) →
      a ≤ b → e.Throughout a b (Labels f) →
      e.Does b (.literal 4 .one) (fun z ↦ (z.rat 4).pos = slot v) →
      SignSearch M N e ready (b + 1) (Function.update f v (some false))
  | extend {a b f u v x y} : SignSearch M N e ready a f → f u = some x → f v = none →
      flipSign x * flipSign y = edgeSign M N u v →
      e.Throughout a b (Labels f) → Predict M N e a b u v x →
      e.Does b (.copy 4 5) (fun z ↦ (z.rat 4).pos = slot v ∧ (z.rat 5).pos = 0) →
      SignSearch M N e ready (b + 1) (Function.update f v (some y))

/-- Compare the predicted column sign with its propagated value. -/
def EdgeTest (M N : Polyhedra.Mat ℤ r s) (e : Execution) (f : SignVertex r s → Option Bool)
    (lo n : ℕ) (i : Fin r) (j : Fin s) (ok : Bool) : Prop :=
  M i j ≠ 0 ∧ ∃ x, f (.inl i) = some x ∧ (f (.inr j)).isSome ∧
    Predict M N e lo n (.inl i) (.inr j) x ∧
    e.Does n (.compare .eq 5 4) (fun z ↦ (z.rat 5).pos = 0 ∧ (z.rat 4).pos = r + j.val) ∧
    e.At (n + 1) (fun z ↦ z.flag = ok)

/-- After propagation every nonzero passes its product test. The last test
supplies the YES bit. With no edges the conjunction starts true. -/
def SignsAgree (M N : Polyhedra.Mat ℤ r s) (e : Execution) (ready last : ℕ)
    (x : Fin r → Bool) (y : Fin s → Bool) : Prop :=
  let f := Sum.elim (some ∘ x) (some ∘ y)
  ∃ k, SignSearch M N e ready k f ∧ k ≤ last ∧ e.Throughout k last (Labels f) ∧
    (∀ i j, M i j ≠ 0 → flipSign (x i) * flipSign (y j) = M i j * N i j ∧
      ∃ n ≤ last, EdgeTest M N e f k n i j true) ∧
    ((∃ i j, EdgeTest M N e f k last i j true) ∨
      ((∀ i j, M i j = 0) ∧ e.Does last (.setFlag true) (fun _ ↦ True)))

/-- A conflicting edge closes a simple even cycle. Column b[t] joins row a[t]
to the next row cyclically. The search has labelled its vertices, and product
-1 forces a conflict on at least one of its edges.
For two TU signings the products on chordless cycles are +1 by cancellation
of the two determinant terms, and splitting at chords gives +1 on every cycle. -/
def SignConflict (M N : Polyhedra.Mat ℤ r s) (e : Execution) (ready last : ℕ) : Prop :=
  ∃ f stop, SignSearch M N e ready stop f ∧ e.Throughout stop last (Labels f) ∧
    ∃ (k : ℕ) (a : Fin k → Fin r) (b : Fin k → Fin s), 2 ≤ k ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ t, (f (.inl (a t))).isSome ∧ (f (.inr (b t))).isSome) ∧
    (∏ t, (M (a t) (b t) * N (a t) (b t)) *
      (M (a (finRotate k t)) (b t) * N (a (finRotate k t)) (b t))) = -1 ∧
    ∃ t, EdgeTest M N e f stop last (a t) (b t) false ∨
      EdgeTest M N e f stop last (a (finRotate k t)) (b t) false

def reorient {v e : ℕ} (G : Polyhedra.Digraph v e) (x : Fin e → Bool) : Polyhedra.Digraph v e :=
  ⟨fun i ↦ if x i then G.head i else G.tail i, fun i ↦ if x i then G.tail i else G.head i⟩

/-! ## Machine input, output and rejection record -/

abbrev Output := IntegerTape.Word × List ℚ

def entries (M : Polyhedra.Mat ℤ r s) : List ℚ := RationalSolve.rowMajor (M.map Int.cast)

/-- Tape 0 holds the two integer dimension values and tape 1 the single row-major
block. The binary input word below encodes exactly these dimensions and entries.
Neither interface supplies a unary expansion of a dimension or an auxiliary witness. -/
def input (M : Polyhedra.Mat ℤ r s) : IntegerTape.Store :=
  IntegerTape.initial [] [[(r : ℚ), (s : ℚ)], entries M]

def inputBits (M : Polyhedra.Mat ℤ r s) : IntegerTape.Word := RationalTape.inputWord r s [entries M]

/-- Four arrays in order: tree tails, tree heads, column tails, column heads.
The respective lengths are r, r, s, s and the original labels index each array. -/
def endpoints (T : TreeEdges r) (P : ColumnPairs r s) : List ℚ :=
  IntegerTape.idArray T.tail ++ IntegerTape.idArray T.head ++ IntegerTape.idArray P.tail ++ IntegerTape.idArray P.head

def rejected : Output := ([false], [])

/-- Only the original input, the support flag and the provisional endpoints on
tape 2 cross the phase boundary. All heads are at zero and all scratch is blank. -/
def boundary (M : Polyhedra.Mat ℤ r s) (ok : Bool) (data : List ℚ) : IntegerTape.Store :=
  { IntegerTape.initial [] [[(r : ℚ), (s : ℚ)], entries M, data] with flag := ok }

/-- Even the choices of orientations, vertex names and loop locations depend
only on the support. No choice of a valid table can pass along a sign decision. -/
def Handoff (M : Polyhedra.Mat ℤ r s) (support : IntegerTape.Program) (mid : IntegerTape.Store)
    (ok : Bool) (data : List ℚ) : Prop :=
  mid = boundary M ok data ∧
    ∀ B : Polyhedra.Mat ℤ r s, (∀ i j, Polyhedra.Ternary (B i j)) →
      (∀ i j, B i j ≠ 0 ↔ M i j ≠ 0) →
      ∃ t, IntegerTape.Executes support (input B) t (boundary B ok data)

/-- All primitive instructions with a rational source on tape 1. -/
def ReadsMatrix : IntegerTape.Instr → Prop
  | .base (.copy _ a) | .base (.emitRat a) => a = 1
  | .base (.field _ _ a b) | .base (.compare _ a b) | .divmod _ _ a b => a = 1 ∨ b = 1
  | _ => False

/-- The sign program reads every endpoint from tape 2 and constructs the
row-major path matrix on tape 3 before consulting the signed input. The two
source arrays and then the path matrix persist through the deciding test. -/
def PathPhase (M : Polyhedra.Mat ℤ r s) (T : TreeEdges r) (P : ColumnPairs r s)
    (e : Execution) (ready last : ℕ) : Prop :=
  ready ≤ last ∧
    e.Throughout 0 last (fun z ↦ Holds z 1 (entries M) ∧ Holds z 2 (endpoints T P)) ∧
    (∀ i : Fin (endpoints T P).length, ∃ n < ready,
      e.Does n (.copy 6 2) (fun z ↦ (z.rat 2).pos = i.val ∧ (z.rat 6).pos = i.val)) ∧
    (∀ n < ready, ∀ op k z, IntegerTape.Reach none IntegerTape.noCalls [some e.prog] e.start
      (e.trace.take n) (some (.op op) :: k) z → ¬ ReadsMatrix op) ∧
    e.Throughout ready last (fun z ↦ Holds z 3 (entries (Polyhedra.pathMatrix T P)))

/-- The support and sign observations use prefixes of the very executions in
`Statement`. A support failure passes straight through. On support success the
instruction immediately following the deciding sign test emits its flag. -/
def PhaseResult (M : Polyhedra.Mat ℤ r s) (support signs : IntegerTape.Program) (t u : IntegerTape.Trace)
    (mid : IntegerTape.Store) (out : Output) : Prop :=
  let a : Execution := ⟨support, input M, t⟩
  let b : Execution := ⟨signs, mid, u⟩
  (out = rejected → ¬ Realizable M) ∧ ∃ finish,
    ((Handoff M support mid false [] ∧ SupportRun M a 0 finish Finset.univ none ∧
      (¬ ∃ T P, ModelsSupport M T P) ∧
      (∃ n, b.Throughout 0 n (· = mid) ∧ b.Does n .emitTag (· = mid)) ∧ out = rejected) ∨
     (∃ T P, SupportRun M a 0 finish Finset.univ (some T) ∧ ModelsSupport M T P ∧
       Handoff M support mid true (endpoints T P) ∧
       ∃ ready last, PathPhase M T P b ready last ∧
         b.Does (last + 1) .emitTag (fun z ↦ z.result = ([], [])) ∧
         let N := Polyhedra.pathMatrix T P
         ((∃ x y, SignsAgree M N b ready last x y ∧
             let T' := reorient T x
             let P' := reorient P y
             T'.Tree ∧ Polyhedra.pathMatrix T' P' = M ∧ out = ([true], endpoints T' P')) ∨
           (SignConflict M N b ready last ∧ out = rejected))))

/-- Opcode and payload for each charged event. The four field operations have
distinct opcodes. Each stored number is encoded by its normalized rational word. -/
def eventFields : IntegerTape.Event → ℕ × IntegerTape.Word
  | .base .tick => (0, [])
  | .base (.store q) => (1, RationalTape.ratWord q)
  | .base (.field .add q) => (2, RationalTape.ratWord q)
  | .base (.field .sub q) => (3, RationalTape.ratWord q)
  | .base (.field .mul q) => (4, RationalTape.ratWord q)
  | .base (.field .div q) => (5, RationalTape.ratWord q)
  | .base (.comparison b) => (6, [b])
  | .base (.writeBit b) => (7, [b])
  | .base (.oracle w b) => (8, b :: w)
  | .base .enter => (9, [])
  | .base .leave => (10, [])
  | .divmod q rem => (11, encPair encBits encBits (RationalTape.ratWord q, RationalTape.ratWord rem))

def traceBits (t : IntegerTape.Trace) : IntegerTape.Word :=
  encList encBits (t.map fun e ↦ encPair encNat encBits (eventFields e))

/-- The first trace runs the support code on the input. The second runs the sign
code from its exact terminal store, propagating a support failure immediately.
The two framed streams can be replayed transition by transition from the input. -/
def record (t u : IntegerTape.Trace) : IntegerTape.Word := encPair encBits encBits (traceBits t, traceBits u)

def RejectingRecord (support signs : IntegerTape.Program) (M : Polyhedra.Mat ℤ r s) (w : IntegerTape.Word) : Prop :=
  ∃ t mid u halt, IntegerTape.Executes support (input M) t mid ∧ IntegerTape.Executes signs mid u halt ∧
    halt.result = rejected ∧ w = record t u

/-- Public YES is the endpoint table. Public NO consists of a false tag bit followed
by the actual rejecting record. Its production is charged to the public program. -/
def publicResult (out : Output) (t u : IntegerTape.Trace) : Output :=
  if out = rejected then (false :: record t u, []) else out

def outputBits (out : Output) : IntegerTape.Word :=
  encPair encBits (encList encBits) (out.1, out.2.map RationalTape.ratWord)

/-- A fixed deterministic multitape machine, with finite control and binary alphabet. -/
structure BitMachine where
  tapes : ℕ
  states : ℕ
  tm : Turing.MultiTapeTM tapes Bool (Fin states)

def BitMachine.returns (B : BitMachine) (src dst : IntegerTape.Word) (steps : ℕ) : Prop :=
  ∃ n ≤ steps, let cfg := B.tm.runFrom (B.tm.initCfg src) n
               cfg.Halted ∧ cfg.output = dst

/-- The bit verifier tests arbitrary purported records. Acceptance is equivalent to
matching both executions, including the initial input and the rejecting halt. For a
produced record its length is already polynomial in 1+r+s. -/
def ChecksRecords (check : BitMachine) (support signs : IntegerTape.Program) (M : Polyhedra.Mat ℤ r s)
    (C d : ℕ) : Prop :=
  ∀ w : IntegerTape.Word, ∃ valid : Bool, (valid = true ↔ RejectingRecord support signs M w) ∧
    check.returns (encPair encBits encBits (inputBits M, w)) [valid]
      (C * (1 + r + s + w.length) ^ d)

def Statement : Prop :=
  ∃ (support signs emit : IntegerTape.Program) (binary check : BitMachine) (C d : ℕ),
    IntegerTape.OracleFree support ∧ IntegerTape.OracleFree signs ∧ IntegerTape.OracleFree emit ∧
    ∀ (r s : ℕ) (M : Polyhedra.Mat ℤ r s), (∀ i j, Polyhedra.Ternary (M i j)) →
      let work := C * (1 + r + s) ^ d
      let bits := C * (1 + (inputBits M).length) ^ d
      ChecksRecords check support signs M C d ∧
      ∃ t mid u halt, IntegerTape.Executes support (input M) t mid ∧ IntegerTape.Executes signs mid u halt ∧
        IntegerTape.Within (input M) (t ++ u) work bits ∧
        PhaseResult M support signs t u mid halt.result ∧
        let out := publicResult halt.result t u
        IntegerTape.ReturnsWithin emit (input M) work bits (· = out) ∧
        binary.returns (inputBits M) (outputBits out) work

end GroupOptimization.TreePaths
