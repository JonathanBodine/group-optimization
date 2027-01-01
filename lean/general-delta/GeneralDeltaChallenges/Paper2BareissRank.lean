import GeneralDeltaChallenges.Paper2BareissCost

/-! # Theorem 2.4(1), fraction-free Gauss–Jordan on dense arrays

The smaller dimension is the number of rows. Row slots stay fixed and
`R` marks pivoted slots. The permutation `σ` assigns a distinct original
column label to each slot. A pivot replaces one label by a swap, with both
directions of the permutation maintained. This gives the same fraction-free
update without physically moving rows or columns. The companion matrix
initially contains the identity. All divisions must be exact in ℤ.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix

variable {p q n : ℕ}

structure Tableau (p q : ℕ) where
  B : Grid p q
  U : Grid p p
  d : ℤ
  R : Finset (Fin p)
  σ : Equiv.Perm (Fin q)
  neg : Bool

def slot (h : p ≤ q) (T : Tableau p q) (i : Fin p) := T.σ (Fin.castLE h i)

def initial (M : Grid p q) (I : Grid p p) (o : ℤ) : Tableau p q :=
  ⟨M,I,o,∅,1,false⟩

/-- One scalar update in either block. -/
def cell (T : Tableau p q) (i : Fin p) (j : Fin q) (A : Grid p n) (a : Fin p) (b : Fin n) :=
  Run.seq (Run.control 2 ()) <|
    if a = i then Run.load (A i b) else
      let x := Run.mul (T.B i j) (A a b)
      let y := Run.mul (T.B a j) (A i b)
      let z := Run.sub x.val y.val
      Run.seq x (Run.seq y (Run.seq z (Run.exactQuo z.val T.d)))

/-- Materialize both new blocks, then update the pivot mask, pivot entry,
permutation arrays and sign. The word allowance includes rebuilding both
permutation arrays and the mask by complete scans. -/
def pivot (h : p ≤ q) (T : Tableau p q) (i : Fin p) (j : Fin q) :=
  let B := Run.dense (cell T i j T.B)
  let U := Run.dense (cell T i j T.U)
  let k := slot h T i
  Run.seq B (Run.seq U (Run.control (32+12*(p+q))
    (Tableau.mk B.val U.val (T.B i j) (insert i T.R) (Equiv.swap k j * T.σ)
      (if k = j then T.neg else !T.neg))))

def eliminate (h : p ≤ q) (z : ℤ) : ℕ → Tableau p q → Run (Tableau p q)
  | 0, T => Run.control 4 T
  | t+1, T =>
    let a := search T.B z T.R
    Run.seq a <| match a.val with
    | none => Run.control 8 T
    | some (i,j) =>
      let b := pivot h T i j
      Run.seq b (Run.seq (Run.control 8 ()) (eliminate h z t b.val))

/-- No unit is needed on the all-zero branch, represented by `none`. -/
def core (h : p ≤ q) (M : Grid p q) (z : ℤ) : Run (Option (Tableau p q)) :=
  let a := search M z ∅
  Run.seq a <| match a.val with
  | none => Run.control 8 none
  | some (i,j) =>
    let o := unitOf (M i j)
    let I := identity p z o.val
    let e := eliminate h z p (initial M I.val o.val)
    Run.seq o (Run.seq I (Run.seq (Run.control (16+12*(p+q)) ())
      (Run.seq e (Run.control 4 (some e.val)))))

/-- Two arrays without repetitions encode the two index subsets in
matched order, with their common size stored explicitly. -/
structure Indices (p q : ℕ) where
  r : ℕ
  row : Fin r → Fin p
  col : Fin r → Fin q

/-- Read the set bits of the row mask in increasing order in one pass,
emitting each row and the corresponding column. -/
def report (h : p ≤ q) : Option (Tableau p q) → Run (Indices p q)
  | none => Run.control 4 ⟨0,Fin.elim0,Fin.elim0⟩
  | some T =>
    let rows := T.R.orderEmbOfFin rfl
    Run.control (8+12*p) ⟨T.R.card,rows,slot h T ∘ rows⟩

def basisOf (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p ≤ q) :=
  let z := zeroOf M hp hq
  let a := core h M z.val
  Run.seq z (Run.seq a (report h a.val))

/-- A transpose is just an exchange of the two index axes. -/
def rankBasis (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q) : Run (Indices p q) :=
  Run.seq (Run.control 8 ()) <| if h : p ≤ q then basisOf M hp hq h
  else
    let a := basisOf Mᵀ hq hp (le_of_not_ge h)
    Run.seq a (Run.control 4 ⟨a.val.r,a.val.col,a.val.row⟩)

def correctSign (neg : Bool) (z x : ℤ) : Run ℤ :=
  Run.seq (Run.control 2 ()) (if neg then Run.sub z x else Run.load x)

/-- Undo the final permutation and correct the sign, reading the inverse
permutation on each entry. The output is required only when nonsingular. -/
def recover (z : ℤ) (T : Tableau n n) : Run (ℤ × Grid n n) :=
  let d := correctSign T.neg z T.d
  let U := Run.dense fun i j ↦ Run.seq (Run.control 3 ())
    (correctSign T.neg z (T.U (T.σ.symm i) j))
  Run.seq d (Run.seq U (Run.control 4 (d.val,U.val)))

def square (M : Grid n n) (hn : 1 ≤ n) : Run (ℤ × Grid n n) :=
  let z := zeroOf M hn hn
  let a := core le_rfl M z.val
  Run.seq z (Run.seq a <| match a.val with
    | none => Run.control 4 (z.val,M)
    | some T => recover z.val T)

def Indices.spec (M : Grid p q) (x : Indices p q) : Prop :=
  x.r = (M.map (Int.castRingHom ℚ)).rank ∧
  Function.Injective x.row ∧ Function.Injective x.col ∧ (M.submatrix x.row x.col).det ≠ 0

/-- The size of a binary index is logarithmic. The last bound is also
given separately in terms of the binary input length. -/
def BareissCost {α : Type} (M : Grid p q) (a : Run α) : Prop :=
  let d := min p q
  let K := max (height M) 2
  a.valid ∧
  a.ops ≤ 1024*p*q*d ∧
  a.bitCost (p*q+2).size ≤ 1024*p*q*d*(p*q+2).size ∧
  a.storage ≤ 8 * (d * ((d+1)*K).size + 1) ∧
  a.storage ≤ 64 * (length M + 1)^2

def RankAndAdjugate : Prop :=
  (∀ {p q : ℕ} (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q),
    let a := rankBasis M hp hq
    a.val.spec M ∧ BareissCost M a) ∧
  (∀ {n : ℕ} (M : Grid n n) (hn : 1 ≤ n),
    let a := square M hn
    BareissCost M a ∧
    (M.det ≠ 0 → a.val.1 = M.det ∧ a.val.2 = M.adjugate ∧ M * a.val.2 = M.det • 1))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
