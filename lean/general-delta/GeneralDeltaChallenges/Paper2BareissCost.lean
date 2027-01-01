import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Theorem 2.4, costs of the integer array algorithms

A run records the result of a straight-line block, conditional, or loop,
together with its numerical operations, index/control words, maximum
magnitude, and the domain and exactness checks for all divisions. These
four annotations describe execution and are not themselves computed.

The arrays are dense, with a separate index for each axis. Word charges
cover reading, writing, copying, incrementing, comparing and branching
on indices and flags, including loop control. Each word costs its full
binary width. Only dimensions and indices, never integer data or the
resource annotations, are used as addresses. Table construction pays
for every cell even when a later use only inspects part of the table.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

abbrev Grid (p q : ℕ) := Matrix (Fin p) (Fin q) ℤ

variable {α β : Type} {p q : ℕ}

structure Run (α : Type) where
  val : α
  ops : ℕ
  words : ℕ
  peak : ℕ
  valid : Prop

namespace Run

/-- Charge the indicated control instructions, with no numerical work. -/
def control (w : ℕ) (x : α) : Run α := ⟨x,0,w,0,True⟩

/-- Charge the first block as well as the continuation chosen using its result. -/
def seq (a : Run α) (b : Run β) : Run β :=
  ⟨b.val,a.ops + b.ops,a.words + b.words,max a.peak b.peak,a.valid ∧ b.valid⟩

/-- Read an integer from a register or a matrix cell (two indices and fetch). -/
def load (x : ℤ) : Run ℤ := ⟨x,0,3,x.natAbs,True⟩

/-- Both operands are already stored. Include addressing, operation dispatch
and writing the output, as well as the unit arithmetic charge. -/
def binary (x y z : ℤ) : Run ℤ :=
  ⟨z,1,8,max (max x.natAbs y.natAbs) z.natAbs,True⟩

def sub (x y : ℤ) : Run ℤ := binary x y (x-y)
def mul (x y : ℤ) : Run ℤ := binary x y (x*y)

def exactQuo (a b : ℤ) : Run ℤ :=
  { binary a b (a/b) with valid := b ≠ 0 ∧ b ∣ a }

/-- The divisor in Euclid's loop is positive. Thus this is floor division. -/
def divMod (a b : ℤ) : Run (ℤ × ℤ) :=
  ⟨(a/b,a%b),1,9,max (max a.natAbs b.natAbs) (max (a/b).natAbs (a%b).natAbs),0 < b⟩

def lt (x y : ℤ) : Run Bool := ⟨decide (x < y),1,8,max x.natAbs y.natAbs,True⟩

/-- Comparing for inequality costs at most two order comparisons. -/
def ne (x y : ℤ) : Run Bool := ⟨decide (x ≠ y),2,16,max x.natAbs y.natAbs,True⟩

/-- A bounded loop filling a new array, including initialization, the end
test, and a store, index increment, comparison and branch at each entry. -/
def tab (f : Fin p → Run α) : Run (Fin p → α) :=
  ⟨fun i ↦ (f i).val, ∑ i, (f i).ops, 2 + ∑ i, ((f i).words + 4),
    Finset.univ.sup (fun i ↦ (f i).peak), ∀ i, (f i).valid⟩

def dense (f : Fin p → Fin q → Run ℤ) : Run (Grid p q) :=
  let a := tab fun i ↦ tab (f i)
  ⟨Matrix.of a.val,a.ops,a.words,a.peak,a.valid⟩

def bitCost (a : Run α) (width : ℕ) := a.words * width

/-- One sign bit and the binary length of the largest absolute value. -/
def storage (a : Run α) := 1 + a.peak.size

end Run

/-- Materialize a zero and a unit using only the input and allowed operations. -/
def zeroOf (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q) : Run ℤ :=
  let x := M ⟨0,hp⟩ ⟨0,hq⟩
  Run.sub x x

def unitOf (x : ℤ) : Run ℤ := Run.exactQuo x x

def identity (n : ℕ) (z o : ℤ) : Run (Grid n n) :=
  Run.dense fun i j ↦ Run.seq (Run.control 2 ()) (Run.load (if i = j then o else z))

/-- Dense signed binary input length, excluding optional delimiters. -/
def length (M : Grid p q) : ℕ :=
  p.size + q.size + ∑ i, ∑ j, (1 + (M i j).natAbs.size)

def height (M : Grid p q) : ℕ := Finset.univ.sup fun i ↦
  Finset.univ.sup fun j ↦ (M i j).natAbs

/-- Lexicographic scan of the indicated rows of a dense matrix for
a nonzero entry. A finite set of row indices is stored as a bit mask.
The list represents the two nested loops. Each iteration pays for both
indices, their updates and end tests, mask lookup and branch control. -/
def scan (M : Grid p q) (z : ℤ) (R : Finset (Fin p)) :
    List (Fin p × Fin q) → Run (Option (Fin p × Fin q))
  | [] => Run.control 4 none
  | (i,j) :: l =>
    let t := Run.ne (M i j) z
    Run.seq (Run.control 16 ()) (Run.seq t
      (if i ∉ R ∧ t.val then Run.control 4 (some (i,j)) else scan M z R l))

def search (M : Grid p q) (z : ℤ) (R : Finset (Fin p)) :=
  scan M z R ((List.finRange p).product (List.finRange q))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
