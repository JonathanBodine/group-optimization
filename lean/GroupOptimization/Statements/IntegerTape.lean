module

public import GroupOptimization.Statements.RationalSolve
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-!
# IntegerTape. Integer division and graph algorithms on the RationalTape tapes

Tape names, cell positions, vertices and arcs start at zero. A primitive reads one cell per
operand. All operands are read before any destination is written. The only new primitive writes
two integers and takes one step. Each tape move, bit instruction, control step, call entry and
return also takes one step. Indexing a variable cell requires moving a head.

The graph input is a directed multigraph given by two endpoint arrays. Equal endpoint pairs
can have different arc IDs, weights and capacities. Shortest-path, component and cut witnesses
use the original IDs. The cited graph running times use adjacency-list access. The bounds
below charge the whole sequential tape execution, including movement to those entries.
-/

@[expose] public section

namespace GroupOptimization.IntegerTape

open Turing.MultiTapeTM

abbrev Store := RationalTape.Store
abbrev Word := RationalTape.Word
abbrev Fits := RationalTape.Fits

/-- Successive bit tapes hold unary dimensions. Each rational block starts at cell zero.
All other cells are blank. The two-dimension case has RationalTape's input convention. -/
def initial (dims : List ℕ) (blocks : List (List ℚ)) : Store :=
  { RationalTape.initial 0 0 blocks with
    bit := fun j ↦ ⟨0, fun i ↦ decide (i < (dims[j]?).getD 0)⟩ }

/-- The arithmetic result on RationalTape register values. A noninteger operand or zero divisor faults.
For a negative divisor the remainder is nonpositive. -/
def divmodValue (x y : ℚ) : Option (ℚ × ℚ) :=
  if x.den = 1 ∧ y.den = 1 ∧ y.num ≠ 0 then
    let q := x.num.fdiv y.num
    some ((q : ℚ), ((x.num - y.num * q : ℤ) : ℚ))
  else none

/-- A multitape TM on normalized RationalTape rational words computes the quotient/remainder pair
or the fault indicator, including the integrality and nonzero checks. -/
def DivmodMachine : Prop :=
  ∃ enc : ℚ ↪ Word, (∀ x, enc x = RationalTape.ratWord x) ∧
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ divmodValue p.1 p.2)
      (encPair enc enc) (encOption (encPair enc enc))

inductive Instr where
  | base (i : RationalTape.Instr)
  | divmod (qDst rDst a b : ℕ)

inductive Code (ι : Type) where
  | skip
  | op (i : Instr)
  | seq (first second : Code ι)
  | branch (yes no : Code ι)
  | loop (body : Code ι)
  | invoke (body : Code ι)
  | hole (label : ι)

abbrev Program := Code Empty
abbrev Stack (ι : Type) := List (Option (Code ι))

def link {ι : Type} (lib : ι → Program) : Code ι → Program
  | .skip => .skip
  | .op i => .op i
  | .seq a b => .seq (link lib a) (link lib b)
  | .branch a b => .branch (link lib a) (link lib b)
  | .loop a => .loop (link lib a)
  | .invoke a => .invoke (link lib a)
  | .hole i => .invoke (lib i)

/-- A syntactic condition on every instruction, including untaken branches. -/
def OracleFree {ι : Type} : Code ι → Prop
  | .op (.base .ask) => False
  | .seq a b | .branch a b => OracleFree a ∧ OracleFree b
  | .loop a | .invoke a => OracleFree a
  | .hole _ => False
  | _ => True

inductive Event where
  | base (e : RationalTape.Event)
  | divmod (quotient remainder : ℚ)

abbrev Trace := List Event

def Event.rationals : Event → List ℚ
  | .base e => e.rational.toList
  | .divmod q r => [q, r]

/-- Includes emissions, overwritten cells, and both results of each integer division. -/
def WritesFit (t : Trace) (bits : ℕ) : Prop :=
  ∀ e ∈ t, ∀ x ∈ e.rationals, RationalTape.ratSize x ≤ bits

def Within (s : Store) (t : Trace) (ops bits : ℕ) : Prop :=
  t.length ≤ ops ∧ Fits s bits ∧ WritesFit t bits

inductive Step (ι : Type) where
  | halt | fault
  | next (e : Event) (s : Store) (k : Stack ι)
  | call (i : ι) (k : Stack ι)

/-- With no oracle an ask faults. A supplied oracle is used for the general RationalTape embedding.
Divmod snapshots both sources. If the two destinations coincide, the remainder is the final
cell value. The event records the quotient and the remainder. -/
def primitive {ι : Type} (oracle : Option (Word → Bool)) (s : Store) (k : Stack ι) :
    Instr → Step ι
  | .base i =>
    match i, oracle with
    | .ask, none => .fault
    | _, _ =>
      match RationalTape.primitive i (.live (oracle.getD (fun _ ↦ false))) s ([] : RationalTape.Stack Empty) with
      | .next e u _ _ => .next (.base e) u k
      | _ => .fault
  | .divmod qDst rDst a b =>
    match divmodValue (s.rat a).read (s.rat b).read with
    | none => .fault
    | some (q, r) => .next (.divmod q r) ((s.putRat qDst q).putRat rDst r) k

/-- The return marker is `none`. An empty stack halts. A fault has no successor. -/
def step {ι : Type} (oracle : Option (Word → Bool)) (s : Store) : Stack ι → Step ι
  | [] => .halt
  | none :: k => .next (.base .leave) s k
  | some c :: k =>
    let tick := fun k' ↦ Step.next (.base .tick) s k'
    match c with
    | .skip => tick k
    | .op i => primitive oracle s k i
    | .seq a b => tick (some a :: some b :: k)
    | .branch a b => tick (some (if s.flag then a else b) :: k)
    | .loop body => tick (if s.flag then some body :: some (.loop body) :: k else k)
    | .invoke body => .next (.base .enter) s (some body :: none :: k)
    | .hole i => .call i k

abbrev Calls (ι : Type) := ι → Store → Trace → Store → Prop

inductive Reach {ι : Type} (oracle : Option (Word → Bool)) (calls : Calls ι) :
    Stack ι → Store → Trace → Stack ι → Store → Prop where
  | refl (k s) : Reach oracle calls k s [] k s
  | next {k s e u rest t k' z} : step oracle s k = .next e u rest →
      Reach oracle calls rest u t k' z → Reach oracle calls k s (e :: t) k' z
  | call {k s i rest inner u t k' z} : step oracle s k = .call i rest →
      calls i s inner u → Reach oracle calls rest u t k' z →
      Reach oracle calls k s (.base .enter :: (inner ++ .base .leave :: t)) k' z

def noCalls : Calls Empty := Empty.elim

def Runs {ι : Type} (oracle : Option (Word → Bool)) (calls : Calls ι) (p : Code ι)
    (s : Store) (t : Trace) (z : Store) : Prop :=
  Reach oracle calls [some p] s t [] z

def ExecutesWith (oracle : Option (Word → Bool)) (p : Program) : Store → Trace → Store → Prop :=
  Runs oracle noCalls p

/-- The default execution used by the algorithms supplies no oracle. -/
abbrev Executes := ExecutesWith none

def Determinism : Prop :=
  ∀ oracle p s t u z w, ExecutesWith oracle p s t z → ExecutesWith oracle p s u w →
    t = u ∧ z = w

def CallComposition : Prop :=
  ∀ (lib : ℕ → Program) (p : Code ℕ) oracle s t z,
    Runs oracle (fun i ↦ ExecutesWith oracle (lib i)) p s t z ↔
      ExecutesWith oracle (link lib p) s t z

def PrefixSizes : Prop :=
  ∀ oracle k rest s z t bits, Reach oracle noCalls k s t rest z →
    Fits s bits → WritesFit t bits → Fits z bits

/-- Relabel each primitive without introducing an invocation or any other control transition. -/
def liftTape {ι : Type} : RationalTape.Code ι → Code ι
  | .skip => .skip
  | .op i => .op (.base i)
  | .seq a b => .seq (liftTape a) (liftTape b)
  | .branch a b => .branch (liftTape a) (liftTape b)
  | .loop a => .loop (liftTape a)
  | .invoke a => .invoke (liftTape a)
  | .hole i => .hole i

/-- The complete trace and return store are preserved. The second clause removes the oracle
entirely for RationalSolve's syntactically oracle-free code. -/
def Lift : Prop :=
  (∀ f p s t z, ExecutesWith (some f) (liftTape p) s t z ↔
    ∃ u, RationalTape.Executes f p s u z ∧ t = u.map Event.base) ∧
  ∀ (p : RationalTape.Program), RationalSolve.OracleFree p → OracleFree (liftTape p) ∧
    ∀ f s t z, Executes (liftTape p) s t z ↔ ExecutesWith (some f) (liftTape p) s t z

/-- A charged execution with a postcondition on the actual tagged output. -/
def ReturnsWithin (p : Program) (s : Store) (ops bits : ℕ)
    (post : Word × List ℚ → Prop) : Prop :=
  ∃ t z, Executes p s t z ∧ Within s t ops bits ∧ post z.result

/-! ## Graph inputs and costs -/

variable {n m : ℕ}

def idArray {k h : ℕ} (a : Fin k → Fin h) : List ℚ :=
  List.ofFn fun i ↦ ((a i).val : ℚ)

/-! ## Integral max-flow/min-cut by shortest residual augmentations -/

end GroupOptimization.IntegerTape
