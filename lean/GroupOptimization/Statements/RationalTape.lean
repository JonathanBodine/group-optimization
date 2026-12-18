module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Challenges.Model

/-!
# RationalTape. A cost model for uniform rational programs

The finite code names tapes by literal natural numbers. A rational or Boolean operand is the
single cell under the named head. An indexed access can be implemented by moving a head and
paying for every move. Tape numbers and positions start at zero. Only the first two bit tapes
carry initial data, namely the two unary dimensions. Input rational blocks start at the origins
of successive rational tapes. All other cells start at zero or false. The top-level result is
a bit tag and a tuple of rationals emitted one entry at a time. Callers and callees share
tapes, so argument assembly and result copying use ordinary instructions.

A closed program has no subroutine holes. Open code is a finite template for linking separately
specified routines. Each transition of closed code costs one, including a loop test, a bit
write, or an oracle reply. Trace annotations and the clock of a bounded evaluator are external
to the program. In particular the coefficient lengths are available only in specifications.
-/

@[expose] public section

namespace GroupOptimization.RationalTape

open Turing.MultiTapeTM

abbrev Word := List Bool

/-- Size of a vector, or of a matrix flattened in row-major order. -/
def entriesSize (xs : List ℚ) : ℕ := xs.length + (xs.map ratSize).sum

/-- Frontier's rational wire word, written with its elementary codecs. The low bit of the
magnitude comes first. The framed sign/magnitude numerator precedes the binary denominator. -/
def ratWord (q : ℚ) : Word :=
  encPair encBits encNat (decide (q.num < 0) :: encNat q.num.natAbs, q.den)

/-- A binary dimension header followed by framed blocks of framed normalized rational words.
For LP the blocks are the rows of A concatenated in increasing order, then b, then c (three
blocks in total). -/
def inputWord (m n : ℕ) (blocks : List (List ℚ)) : Word :=
  encPair (encPair encNat encNat) (encList (encList encBits))
    ((m, n), blocks.map (List.map ratWord))

/-- Algebraic dot product on an ordered list of factor pairs. -/
def sumProducts (pairs : List (ℚ × ℚ)) : ℚ := (pairs.map fun (x, y) => x * y).sum

/-- S1 and S2 size bounds, also for an arbitrary ordered sublist of products, including every
partial accumulator. The maxima account for the empty product and the empty sum. -/
def SizeBounds : Prop :=
  (∀ xs : List ℚ, ratSize xs.prod ≤ max 3 (xs.map ratSize).sum) ∧
  (∀ a b : ℚ, b ≠ 0 → ratSize (a / b) ≤ ratSize a + ratSize b) ∧
  ∀ terms selected : List (ℚ × ℚ), selected.Sublist terms →
    ratSize (sumProducts selected) ≤
      max 2 (2 * (terms.map fun (x, y) => ratSize x + ratSize y).sum)

inductive FieldOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def FieldOp.value : FieldOp → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

inductive Test where
  | eq | lt | le

def Test.value : Test → ℚ → ℚ → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

/-- Actual finite multitape bit machines for exactly the values used below. Division uses
the equality test against zero before using the quotient on its legal domain. The embedding is
specified pointwise on every rational, so it fixes the wire representation uniquely. -/
def PrimitiveMachines : Prop :=
  ∃ enc : ℚ ↪ Word, (∀ q, enc q = ratWord q) ∧
    (∀ op : FieldOp, ComputableInPolyTime (fun p : ℚ × ℚ => op.value p.1 p.2)
      (encPair enc enc) enc) ∧
    (∀ test : Test, ComputableInPolyTime (fun p : ℚ × ℚ => test.value p.1 p.2)
      (encPair enc enc) encBool)

inductive Dir where
  | left | right

inductive Literal where
  | zero | one | negOne

def Literal.value : Literal → ℚ
  | .zero => 0
  | .one => 1
  | .negOne => -1

/-- A semi-infinite tape. Moving left at the origin stays there. The natural-valued head
position is part of the semantics. A program can only move it one cell at a time. -/
structure Tape (α : Type) where
  pos : ℕ
  cell : ℕ → α

def Tape.read {α : Type} (t : Tape α) : α := t.cell t.pos

def Tape.move {α : Type} (t : Tape α) (d : Dir) : Tape α :=
  { t with pos := match d with | .left => t.pos - 1 | .right => t.pos + 1 }

def Tape.write {α : Type} (t : Tape α) (x : α) : Tape α :=
  { t with cell := Function.update t.cell t.pos x }

structure Store where
  rat : ℕ → Tape ℚ
  bit : ℕ → Tape Bool
  flag : Bool
  /-- Most recently written bit first. The oracle reads the chronological word. -/
  queryRev : Word
  tagRev : Word
  outputRev : List ℚ

/-- Tagged tuple at halt, in emission order. -/
def Store.result (s : Store) : Word × List ℚ := (s.tagRev.reverse, s.outputRev.reverse)

def initial (m n : ℕ) (blocks : List (List ℚ)) : Store where
  rat := fun j => ⟨0, fun i => ((blocks[j]?).getD [])[i]?.getD 0⟩
  bit := fun j => ⟨0, fun i => decide (i < (if j = 0 then m else if j = 1 then n else 0))⟩
  flag := false
  queryRev := []
  tagRev := []
  outputRev := []

def Store.putRat (s : Store) (t : ℕ) (q : ℚ) : Store :=
  { s with rat := Function.update s.rat t ((s.rat t).write q) }

/-- For arithmetic and copy the destination tape is the first tape operand. All sources
are read before writing, even if tape names coincide. `push` writes exactly one query bit.
`pop` reads/removes the newest bit (false on empty), and `pending` tests for any buffered bit.
`ask` consumes the buffer and sets the flag to the externally supplied membership bit. -/
inductive Instr where
  | literal (dst : ℕ) (val : Literal)
  | copy (dst src : ℕ)
  | field (op : FieldOp) (dst a b : ℕ)
  | compare (test : Test) (a b : ℕ)
  | ratMove (t : ℕ) (d : Dir)
  | bitMove (t : ℕ) (d : Dir)
  | bitRead (t : ℕ)
  | bitWrite (t : ℕ)
  | setFlag (b : Bool)
  | push | pop | pending | ask
  | emitTag
  | emitRat (t : ℕ)

/-- Finite first-order syntax. `branch` and `loop` test the flag; each successful loop test
runs the body and then retests. `invoke` executes an ordinary closed-over body by reference
to the same store. `hole` marks a subroutine site of an open template. -/
inductive Code (ι : Type) where
  | skip
  | op (instr : Instr)
  | seq (first second : Code ι)
  | branch (yes no : Code ι)
  | loop (body : Code ι)
  | invoke (body : Code ι)
  | hole (name : ι)

abbrev Program := Code Empty

/-- Install finite code at each call site. Only the finitely many labels written in the caller
are consulted, all at link time. The resulting program has no holes. -/
def link {ι : Type} (library : ι → Program) : Code ι → Program
  | .skip => .skip
  | .op i => .op i
  | .seq a b => .seq (link library a) (link library b)
  | .branch a b => .branch (link library a) (link library b)
  | .loop a => .loop (link library a)
  | .invoke a => .invoke (link library a)
  | .hole i => .invoke (library i)

/-- Each event costs one step. Data on events are observations for the proof, inaccessible to
the program. Both literal/copy writes and arithmetic writes record the actual normalized value. -/
inductive Event where
  | tick
  | store (q : ℚ)
  | field (op : FieldOp) (q : ℚ)
  | comparison (bit : Bool)
  | writeBit (bit : Bool)
  | oracle (word : Word) (answer : Bool)
  | enter | leave
  deriving Repr

abbrev Trace := List Event

def Event.rational : Event → Option ℚ
  | .store q | .field _ q => some q
  | _ => none

def Event.query : Event → Option Word
  | .oracle w _ => some w
  | _ => none

def queries (t : Trace) : List Word := t.filterMap Event.query

def Fits (s : Store) (bound : ℕ) : Prop :=
  (∀ tape pos, ratSize ((s.rat tape).cell pos) ≤ bound) ∧
  ∀ q ∈ s.outputRev, ratSize q ≤ bound

/-- Includes overwritten temporaries. Use together with `Fits` on the initial store. -/
def WritesFit (t : Trace) (bound : ℕ) : Prop :=
  ∀ q ∈ t.filterMap Event.rational, ratSize q ≤ bound

/-- Ordinary runs use one fixed characteristic function. Replay has only the stream of
earlier comparison and oracle bits in chronological order. -/
inductive Driver where
  | live (oracle : Word → Bool)
  | replay (history : List Bool)

/-- `none` on the control stack is a pending subroutine return. An empty stack halts. -/
abbrev Stack (ι : Type) := List (Option (Code ι))

inductive Step (ι : Type) where
  | halt | fault
  | next (e : Event) (s : Store) (k : Stack ι) (d : Driver)
  | call (label : ι) (rest : Stack ι)
  | awaiting (word : Word)

/-- Interpret one primitive. Replay skips all rational writes and never inspects a rational:
both comparison outcomes and earlier oracle replies come from its finite input. -/
def primitive {ι : Type} (i : Instr) (d : Driver) (s : Store) (k : Stack ι) : Step ι :=
  let next := fun e u => Step.next e u k d
  let flag := fun b => next .tick { s with flag := b }
  let write := fun t q => next (.store q) (s.putRat t q)
  let r := fun j => (s.rat j).read
  match i with
  | .literal t v => match d with
    | .live _ => write t v.value
    | .replay _ => next .tick s
  | .copy t a => match d with
    | .live _ => write t (r a)
    | .replay _ => next .tick s
  | .field op t a b => match d with
    | .live _ =>
      if op = .div ∧ r b = 0 then .fault
      else
        let q := op.value (r a) (r b)
        next (.field op q) (s.putRat t q)
    | .replay _ => next .tick s
  | .compare test a b => match d with
    | .live _ =>
      let v := test.value (r a) (r b)
      next (.comparison v) { s with flag := v }
    | .replay (v :: vs) => .next (.comparison v) { s with flag := v } k (.replay vs)
    | .replay [] => .fault
  | .ratMove t dir => next .tick { s with rat := Function.update s.rat t ((s.rat t).move dir) }
  | .bitMove t dir => next .tick { s with bit := Function.update s.bit t ((s.bit t).move dir) }
  | .bitRead t => flag (s.bit t).read
  | .bitWrite t => next .tick { s with bit := Function.update s.bit t ((s.bit t).write s.flag) }
  | .setFlag b => flag b
  | .push => next (.writeBit s.flag) { s with queryRev := s.flag :: s.queryRev }
  | .pop => next .tick { s with flag := s.queryRev.headD false, queryRev := s.queryRev.tail }
  | .pending => flag (!s.queryRev.isEmpty)
  | .emitTag => next .tick { s with tagRev := s.flag :: s.tagRev }
  | .emitRat t => match d with
    | .live _ => next (.store (r t)) { s with outputRev := r t :: s.outputRev }
    | .replay _ => next .tick s
  | .ask =>
    let w := s.queryRev.reverse
    let reply := fun v d' => Step.next (.oracle w v) { s with flag := v, queryRev := [] } k d'
    match d with
    | .live f => reply (f w) d
    | .replay (v :: vs) => reply v (.replay vs)
    | .replay [] => .awaiting w

/-- Deterministic small step. A division fault has no successor and cannot return as a
successful prefix or call. Each administrative transition also emits an event. -/
def step {ι : Type} (d : Driver) (s : Store) : Stack ι → Step ι
  | [] => .halt
  | none :: k => .next .leave s k d
  | some c :: k =>
    let go := fun k' => Step.next .tick s k' d
    match c with
    | .skip => go k
    | .op i => primitive i d s k
    | .seq a b => go (some a :: some b :: k)
    | .branch a b => go (some (if s.flag then a else b) :: k)
    | .loop body => go (if s.flag then some body :: some (.loop body) :: k else k)
    | .invoke body => .next .enter s (some body :: none :: k) d
    | .hole i => .call i k

/-- An open call specification relates the actual entry store, the callee's internal trace,
and its return store. It has no role in closed-code transitions. -/
abbrev Calls (ι : Type) := ι → Store → Trace → Store → Prop

/-- Finite execution prefixes. The open-template rule splices the callee's entire trace
between the charged entry and return events. -/
inductive Reach {ι : Type} (f : Word → Bool) (calls : Calls ι) :
    Stack ι → Store → Trace → Stack ι → Store → Prop where
  | refl (k s) : Reach f calls k s [] k s
  | next {k s e u rest t k' z} :
      step (.live f) s k = .next e u rest (.live f) →
      Reach f calls rest u t k' z → Reach f calls k s (e :: t) k' z
  | call {k s i rest inner u t k' z} :
      step (.live f) s k = .call i rest → calls i s inner u →
      Reach f calls rest u t k' z →
      Reach f calls k s (.enter :: (inner ++ (.leave :: t))) k' z

def noCalls : Calls Empty := Empty.elim

def Runs {ι : Type} (f : Word → Bool) (calls : Calls ι) (p : Code ι)
    (s : Store) (t : Trace) (z : Store) : Prop :=
  Reach f calls [some p] s t [] z

/-- Successful finite execution of one fixed program. The trace and output result from the
small steps. The external clock used for bounded evaluation is absent from this definition. -/
def Executes (f : Word → Bool) (p : Program) : Store → Trace → Store → Prop :=
  Runs f noCalls p

/-- A rational-size bound is inherited at every prefix when it holds initially and on all
writes of that prefix. This includes the cells to be returned and all callee temporaries. -/
def PrefixSizes : Prop :=
  ∀ (f : Word → Bool) (k rest : Stack Empty) (s z : Store) (t : Trace) (bound : ℕ),
    Reach f noCalls k s t rest z → Fits s bound → WritesFit t bound → Fits z bound

def Code.usesOnly {ι : Type} (allowed : Instr → Bool) : Code ι → Prop
  | .skip => True
  | .op i => allowed i = true
  | .seq a b | .branch a b => a.usesOnly allowed ∧ b.usesOnly allowed
  | .loop a | .invoke a => a.usesOnly allowed
  | .hole _ => False

/-- Upper end (exclusive) of the bit-tape names in this finite code. -/
def Code.bitLimit {ι : Type} : Code ι → ℕ
  | .op (.bitMove j _) | .op (.bitRead j) | .op (.bitWrite j) => j + 1
  | .seq a b | .branch a b => max a.bitLimit b.bitLimit
  | .loop a | .invoke a => a.bitLimit
  | _ => 0

def shiftBits (base : ℕ) : Instr → Instr
  | .bitMove j d => .bitMove (base + j) d
  | .bitRead j => .bitRead (base + j)
  | .bitWrite j => .bitWrite (base + j)
  | i => i

def Fresh (base : ℕ) (s : Store) : Prop :=
  ∀ j, base ≤ j → (s.bit j).pos = 0 ∧ ∀ i, (s.bit j).cell i = false

end GroupOptimization.RationalTape
