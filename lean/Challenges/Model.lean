module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas

/-!
# Arithmetic programs and their costs

`Code` and `Exec` describe the rational machine with a set-value oracle.
`WithRequests` interprets the same code when a call can return a set.
`ICode` and `IExec` extend the silent machine with Euclidean division.
`IWithRequests` interprets solver calls in Theorem 15.1 of the integer programming paper.
The word count charges for data movement independently of rational bit width.

In Appendix D of the paper on submodular minimization a fixed group is numbered
by indices below its order. Its addition table is part of the input. Reducing integer
coefficients uses division followed by ordinary comparisons with the fixed list
of residue tuples. Neither register-to-index conversion nor group arithmetic is
a primitive instruction.
-/

@[expose] public section

namespace GroupOptimization

namespace RationalTape

/-- Appendices D and J. Register size. Lean stores a reduced numerator and positive denominator.
`Nat.size 0 = 0`, so the normalized lengths of zero and one are 2 and 3 respectively. -/
def ratSize (q : ℚ) : ℕ := 1 + q.num.natAbs.size + q.den.size

end RationalTape

namespace GroupSFM.Machine

open RationalTape

/-- Appendices D and J. A value is a bit, an index, a rational register, a pair or a vector.
Vector lengths and indices count in unary when measuring words. -/
inductive Value where
  | bit (b : Bool)
  | idx (i : ℕ)
  | rat (q : ℚ)
  | pair (x y : Value)
  | vec (n : ℕ) (xs : Fin n → Value)

namespace Value

/-- Appendices D and J. Total words, with a tag and length included in each vector. -/
def words : Value → ℕ
  | .idx i => i + 1
  | .rat _ | .bit _ => 1
  | .pair x y => x.words + y.words + 1
  | .vec n f => (∑ i, (f i).words) + n + 1

/-- Appendices D and J. Maximum binary encoding size among all rational registers. -/
def width : Value → ℕ
  | .idx _ | .bit _ => 0
  | .rat q => ratSize q
  | .pair x y => max x.width y.width
  | .vec _ f => Finset.univ.sup fun i ↦ (f i).width

/-- Appendix D. The oracle input consists of one bit per vertex in the prescribed order. -/
def mask {n : ℕ} (A : Finset (Fin n)) : Value :=
  .vec n fun i ↦ .bit (decide (i ∈ A))

/-- Appendix D. Store the entries of a list in order in a vector. -/
def ofList {α : Type*} (enc : α → Value) (xs : List α) : Value :=
  .vec xs.length fun i ↦ enc (xs.get i)

/-- Section 1. The endpoints of a directed arc are given in tail-to-head order. -/
def endpoints {n : ℕ} (a : Fin n × Fin n) : Value := .pair (.idx a.1.val) (.idx a.2.val)

/-- Theorem 1.1 and Section 2.1. A singleton vector carries a minimizing set and its value.
The empty vector reports an empty family without requiring a register or an oracle call. -/
def minimumReply {n : ℕ} (a : Option (Finset (Fin n) × ℚ)) : Value :=
  .ofList (fun (X, z) ↦ .pair (.mask X) (.rat z)) a.toList

/-- Corollaries 1.3 and 5.1. A true tag precedes the selected set. A false tag
distinguishes infeasibility from a feasible empty set with the same mask. -/
def selection {n : ℕ} (X : Option (Finset (Fin n))) : Value :=
  .pair (.bit X.isSome) (.mask (X.getD ∅))

/-- Propositions 5.3 and E.1. Exact integer output in two's complement, with a separate
sign bit and the lower bits least significant first. For −(n+1) complement the bits of n.
The lower vector is empty for 0 and −1. The program must compute the bits itself. -/
def signedBinary : ℤ → Value
  | .ofNat n => .pair (.bit false) (.ofList .bit n.bits)
  | .negSucc n => .pair (.bit true) (.ofList (fun b ↦ .bit (!b)) n.bits)

/-- Appendices D and J. The index of a label under the fixed numbering of a group of order m. -/
def groupIndex {G : Type*} {m : ℕ} (e : Fin m ≃ G) (a : G) : Value :=
  .idx (e.symm a).val

/-- Appendices D and J. Row i, column j contains the index of the sum of labels i and j. -/
def fixedTable {G : Type*} [Add G] {m : ℕ} (e : Fin m ≃ G) : Value :=
  .vec m fun i ↦ .vec m fun j ↦ groupIndex e (e i + e j)

end Value

/-- Appendices D and J. Primitive operations. Type errors, bad indices and division by zero
preclude successful execution. -/
inductive Prim where
  | fst | snd | len | get | not | and | or
  | add | sub | mul | lt | eq
  | addQ | subQ | mulQ | divQ | leQ

/-- Appendices D and J. Semantics of one instruction. The operations fst and snd project from a
pair, and get requires an index strictly below the vector length. -/
def Prim.eval : Prim → Value → Option Value
  | .fst, .pair x _ => some x
  | .snd, .pair _ y => some y
  | .len, .vec n _ => some (.idx n)
  | .get, .pair (.vec n f) (.idx i) =>
    if h : i < n then some (f ⟨i, h⟩) else none
  | .not, .bit x => some (.bit (!x))
  | .and, .pair (.bit x) (.bit y) => some (.bit (x && y))
  | .or, .pair (.bit x) (.bit y) => some (.bit (x || y))
  | .add, .pair (.idx i) (.idx j) => some (.idx (i + j))
  | .sub, .pair (.idx i) (.idx j) => some (.idx (i - j))
  | .mul, .pair (.idx i) (.idx j) => some (.idx (i * j))
  | .lt, .pair (.idx i) (.idx j) => some (.bit (decide (i < j)))
  | .eq, .pair (.idx i) (.idx j) => some (.bit (decide (i = j)))
  | .addQ, .pair (.rat p) (.rat q) => some (.rat (p + q))
  | .subQ, .pair (.rat p) (.rat q) => some (.rat (p - q))
  | .mulQ, .pair (.rat p) (.rat q) => some (.rat (p * q))
  | .divQ, .pair (.rat p) (.rat q) => if q = 0 then none else some (.rat (p / q))
  | .leQ, .pair (.rat p) (.rat q) => some (.bit (decide (p ≤ q)))
  | _, _ => none

/-- Appendix D. Specification of the permitted queries and their answers. -/
structure Oracle where
  n : ℕ
  legal : Finset (Fin n) → Prop
  reply : Finset (Fin n) → ℚ

/-- Appendix D. A program is a finite syntax tree. All operands come from the input,
computed values, iteration indices or replies. There are no literal instructions. -/
inductive Code where
  | prim (op : Prim)
  | ask
  | pair (left right : Code)
  | comp (first second : Code)
  | branch (test yes no : Code)
  | tab (count body : Code)
  | loop (count init body : Code)

/-- Appendices D and J. Time, calls, maximum reply width and maximum register width.
A program cannot inspect these counters. -/
structure Cost where
  time : ℕ
  calls : ℕ
  seen : ℕ
  bits : ℕ

namespace Cost

/-- Appendices D and J. A primitive reads x and writes y, including both parts of a division. -/
def step (x y : Value) : Cost :=
  ⟨(x.words + y.words + 1)^2, 0, 0, max x.width y.width⟩

/-- Appendix D and Theorem 15.1. Charge the request and reply words, count one call
and record the largest register width in the reply. -/
def answer (x y : Value) : Cost :=
  { step x y with calls := 1, seen := y.width }

/-- Appendix D. A scalar query reads a mask and writes one register, costing (x.words + 2)². -/
def query (x : Value) (a : ℚ) : Cost :=
  answer x (.rat a)

/-- Appendices D and J. Combining two runs adds one to the sum of their times. -/
def join (a b : Cost) : Cost :=
  ⟨a.time + b.time + 1, a.calls + b.calls, max a.seen b.seen, max a.bits b.bits⟩

/-- Pair formation in Appendices D and J reads two operands separately and writes
both components and the pair tag. -/
def formPair (y z : Value) : Cost :=
  let result := Value.pair y z
  ⟨(1 + y.words + z.words + result.words)^2, 0, 0, result.width⟩

/-- Appendices D and J. When two programs compute the operands, join their runs
once and pay the additional operation charge for forming the output pair. -/
def pair (a b : Cost) (y z : Value) : Cost :=
  let runs := a.join b
  let op := formPair y z
  { runs with time := runs.time + op.time, bits := max runs.bits op.bits }

/-- Appendices D and J. Sum body costs and add the quadratic iteration overhead. -/
def many {n : ℕ} (a : Fin n → Cost) : Cost :=
  ⟨(∑ i, (a i).time) + (n + 1)^2, ∑ i, (a i).calls,
    Finset.univ.sup fun i ↦ (a i).seen, Finset.univ.sup fun i ↦ (a i).bits⟩

end Cost

/-- Appendix D. Successful execution with exact charges. The body receives the original source
paired with the current index (and, for a loop, the accumulator). On an empty range,
a loop returns its initial state. `Cost.many` charges the body runs and quadratic overhead.
`Cost.join` adds the separate runs computing the count and any initial state. -/
inductive Exec (o : Oracle) : Code → Value → Cost → Value → Prop
  | prim {p x y} (h : Prim.eval p x = some y) : Exec o (.prim p) x (.step x y) y
  | ask {A x} (h : o.legal A) (hx : x = .mask A) :
    Exec o .ask x (.query x (o.reply A)) (.rat (o.reply A))
  | pair {p q x a b y z} (hp : Exec o p x a y) (hq : Exec o q x b z) :
    Exec o (.pair p q) x (.pair a b y z) (.pair y z)
  | comp {p q x a b y z} (hp : Exec o p x a y) (hq : Exec o q y b z) :
    Exec o (.comp p q) x (.join a b) z
  | branchT {p q r x a b y} (hp : Exec o p x a (.bit true)) (hq : Exec o q x b y) :
    Exec o (.branch p q r) x (.join a b) y
  | branchF {p q r x a b y} (hp : Exec o p x a (.bit false)) (hr : Exec o r x b y) :
    Exec o (.branch p q r) x (.join a b) y
  | tab {p q x a n b y} (hp : Exec o p x a (.idx n))
      (hq : ∀ i : Fin n, Exec o q (.pair x (.idx i.val)) (b i) (y i)) :
    Exec o (.tab p q) x (.join a (.many b)) (.vec n y)
  | loop {p q r x a b n c} {y : ℕ → Value} (hp : Exec o p x a (.idx n)) (hq : Exec o q x b (y 0))
      (hr : ∀ i : Fin n, Exec o r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
    Exec o (.loop p q r) x (.join a (.join b (.many c))) (y n)

/-- Appendices D and J. An oracle with no legal queries. -/
def silent : Oracle := ⟨0, fun _ ↦ False, fun _ ↦ 0⟩

/-! ### Calls returning sets

A call takes the place of `Code.ask`. The caller must succeed for every allowed
reply, even if two calls on the same input receive different minimizers.
The postcondition tests the cost and result of each complete execution.

Lemma 2.2, Theorem 6.2 and Proposition C.3 count each ordinary minimization on
L[P,Q] as one request, charged by `Cost.answer`. Corollary 1.3 and Lemma 5.2
charge the full execution of a directed minimum-cut program with no oracle.
Lemma 5.2 also counts that execution as one call and requires exactly one such call.
-/

/-- Section 2.1, Lemma 2.2. A minimization oracle reads the masks of P and Q and returns
an encoded minimizer and value or an empty reply. The predicate specifies which
requests and replies are legal, including any bounds on the sizes of P and Q. -/
def minimizationCall {n : ℕ}
    (legal : Finset (Fin n) → Finset (Fin n) → Option (Finset (Fin n) × ℚ) → Prop)
    (q : Value) (a : Cost) (z : Value) : Prop :=
  ∃ P Q reply, q = .pair (.mask P) (.mask Q) ∧ legal P Q reply ∧
    z = .minimumReply reply ∧ a = .answer q z

/-- Appendix D. Given an input and a condition on the final cost and value,
specify that every allowed execution succeeds and meets that condition. -/
abbrev RunSpec := Value → (Cost → Value → Prop) → Prop

/-- Appendix D. Run a tabulation body at the computed number of indices.
`Fin.snoc` appends the last cost and entry to the preceding tuples. -/
def tabRuns (body : RunSpec) (x : Value) :
    (n : ℕ) → ((Fin n → Cost) → (Fin n → Value) → Prop) → Prop
  | 0, post => post Fin.elim0 Fin.elim0
  | n + 1, post => tabRuns body x n fun costs entries ↦
    body (.pair x (.idx n)) fun t y ↦
      post (Fin.snoc (α := fun _ ↦ Cost) costs t) (Fin.snoc (α := fun _ ↦ Value) entries y)

/-- Appendix D. Run exactly n iterations from the initial accumulator, passing
the source, index and previous accumulator as in `Exec.loop`. Keep all body costs. -/
def loopRuns (body : RunSpec) (x init : Value) :
    (n : ℕ) → ((Fin n → Cost) → Value → Prop) → Prop
  | 0, post => post Fin.elim0 init
  | n + 1, post => loopRuns body x init n fun costs state ↦
    body (.pair x (.pair (.idx n) state)) fun t y ↦
      post (Fin.snoc (α := fun _ ↦ Cost) costs t) y

namespace RunSpec

/-- Appendices D and J. Run both operands on x and charge for forming the pair. -/
def pair (left right : RunSpec) : RunSpec := fun x post ↦
  left x fun a y ↦ right x fun b z ↦ post (.pair a b y z) (.pair y z)

/-- Appendices D and J. Pass the first output to the second program and join the costs. -/
def comp (first second : RunSpec) : RunSpec := fun x post ↦
  first x fun a y ↦ second y fun b z ↦ post (.join a b) z

/-- Appendices D and J. Pay for the test and the selected branch on the original input. -/
def branch (test yes no : RunSpec) : RunSpec := fun x post ↦
  test x fun a flag ↦
    match flag with
    | .bit true => yes x fun b y ↦ post (.join a b) y
    | .bit false => no x fun b y ↦ post (.join a b) y
    | _ => False

/-- Appendices D and J. Compute the vector length and charge for every entry. -/
def tab (count body : RunSpec) : RunSpec := fun x post ↦
  count x fun a length ↦
    match length with
    | .idx n => tabRuns body x n fun costs entries ↦
      post (.join a (.many costs)) (.vec n entries)
    | _ => False

/-- Appendices D and J. Pay for computing the count, initialization and exactly that
many iterations, with the same two joins and iteration overhead as `Exec.loop`. -/
def loop (count init body : RunSpec) : RunSpec := fun x post ↦
  count x fun a length ↦
    match length with
    | .idx n => init x fun b start ↦
      loopRuns body x start n fun costs y ↦ post (.join a (.join b (.many costs))) y
    | _ => False

end RunSpec

/-- Corollary 1.3, Lemmas 2.2 and 5.2, Theorem 6.2 and Proposition C.3.
Interpret each `ask` as the specified subroutine. At least one reply must be legal,
and every legal reply must allow the rest of the computation to succeed. -/
def WithRequests (call : Value → Cost → Value → Prop) : Code → RunSpec
  | .prim op => fun x post ↦ ∃ t y, Exec silent (.prim op) x t y ∧ post t y
  | .ask => fun q post ↦ (∃ a z, call q a z) ∧ ∀ a z, call q a z → post a z
  | .pair p q => RunSpec.pair (WithRequests call p) (WithRequests call q)
  | .comp p q => RunSpec.comp (WithRequests call p) (WithRequests call q)
  | .branch p q r =>
    RunSpec.branch (WithRequests call p) (WithRequests call q) (WithRequests call r)
  | .tab p q => RunSpec.tab (WithRequests call p) (WithRequests call q)
  | .loop p q r => RunSpec.loop (WithRequests call p) (WithRequests call q) (WithRequests call r)

/-! ### Integer division -/

/-- Appendices D and J. Both arguments and results of integer division are exact registers. -/
def Value.integerPair (a b : ℤ) : Value := .pair (.rat a) (.rat b)

/-- Appendices D and J. One new instruction, with rational subprograms and the same control
operations, loop states and time charges as the rational machine. -/
inductive ICode where
  | rational (p : Code)
  | divide
  | pair (left right : ICode)
  | comp (first second : ICode)
  | branch (test yes no : ICode)
  | tab (count body : ICode)
  | loop (count init body : ICode)

/-- Appendices D and J. Division has no execution unless both inputs are integers and the
divisor is strictly positive. On this domain Lean's Euclidean quotient
is the specified floor, also for a negative dividend. -/
inductive IExec : ICode → Value → Cost → Value → Prop
  | rational {p x a y} (h : Exec silent p x a y) : IExec (.rational p) x a y
  | divide {a b : ℤ} {x y : Value} (hb : 0 < b) (hx : x = .integerPair a b)
      (hy : y = .integerPair (a / b) (a % b)) : IExec .divide x (.step x y) y
  | pair {p q x a b y z} (hp : IExec p x a y) (hq : IExec q x b z) :
    IExec (.pair p q) x (.pair a b y z) (.pair y z)
  | comp {p q x a b y z} (hp : IExec p x a y) (hq : IExec q y b z) :
    IExec (.comp p q) x (.join a b) z
  | branchT {p q r x a b y} (hp : IExec p x a (.bit true)) (hq : IExec q x b y) :
    IExec (.branch p q r) x (.join a b) y
  | branchF {p q r x a b y} (hp : IExec p x a (.bit false)) (hr : IExec r x b y) :
    IExec (.branch p q r) x (.join a b) y
  | tab {p q x a n b y} (hp : IExec p x a (.idx n))
      (hq : ∀ i : Fin n, IExec q (.pair x (.idx i.val)) (b i) (y i)) :
    IExec (.tab p q) x (.join a (.many b)) (.vec n y)
  | loop {p q r x a b n c} {y : ℕ → Value} (hp : IExec p x a (.idx n)) (hq : IExec q x b (y 0))
      (hr : ∀ i : Fin n, IExec r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
    IExec (.loop p q r) x (.join a (.join b (.many c))) (y n)

/-- Theorem 15.1. Run integer code with `Code.ask` interpreted solely as a solver request.
Division still uses `IExec.divide`. Both layers use the same control operations and charges. -/
def IWithRequests (call : Value → Cost → Value → Prop) : ICode → RunSpec
  | .rational p => WithRequests call p
  | .divide => fun x post ↦ ∃ t y, IExec .divide x t y ∧ post t y
  | .pair p q => RunSpec.pair (IWithRequests call p) (IWithRequests call q)
  | .comp p q => RunSpec.comp (IWithRequests call p) (IWithRequests call q)
  | .branch p q r =>
    RunSpec.branch (IWithRequests call p) (IWithRequests call q) (IWithRequests call r)
  | .tab p q => RunSpec.tab (IWithRequests call p) (IWithRequests call q)
  | .loop p q r =>
    RunSpec.loop (IWithRequests call p) (IWithRequests call q) (IWithRequests call r)

/-- Appendix D, Corollary 5.1. Compare two equal-length vectors of rational registers.
At coordinate i the loop sees the pair of vectors and (i, agreement so far). -/
def Code.sameTuple : Code :=
  let fst := Code.prim .fst
  let snd := Code.prim .snd
  let i := snd.comp fst
  let x := ((fst.comp fst).pair i).comp (.prim .get)
  let y := ((fst.comp snd).pair i).comp (.prim .get)
  let le := fun a b : Code ↦ (a.pair b).comp (.prim .leQ)
  let eq := ((le x y).pair (le y x)).comp (.prim .and)
  -- The two displayed tuple lengths agree, including for empty tuples.
  let length := fst.comp (.prim .len)
  let yes := (length.pair (snd.comp (.prim .len))).comp (.prim .eq)
  .loop length yes (((snd.comp snd).pair eq).comp (.prim .and))

/-- Appendix D, Corollary 5.1. Given (fixed list of residue tuples, tuple of remainders),
find the index of the unique match. For one modulus in natural order the list is
0 through q − 1. In general it follows the fixed numbering of the group.
The accumulator starts at zero and is replaced by i on a match at position i. -/
def Code.residueIndex : Code :=
  let fst := Code.prim .fst
  let snd := Code.prim .snd
  let i := snd.comp fst
  let row := ((fst.comp fst).pair i).comp (.prim .get)
  let matchesRow := (row.pair (fst.comp snd)).comp .sameTuple
  -- Subtract the length of the supplied list from itself to initialize the index.
  let length := fst.comp (.prim .len)
  let zero := (length.pair length).comp (.prim .sub)
  .loop length zero (.branch matchesRow i (snd.comp snd))

end GroupSFM.Machine

end GroupOptimization
