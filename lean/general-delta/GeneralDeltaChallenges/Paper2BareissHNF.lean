import GeneralDeltaChallenges.Paper2BareissCost
import GeneralDeltaChallenges.Cap

/-! # Theorem 2.4(3), Euclidean column completion

Rows are processed from last to first, putting the pivot of row `i`
directly at `n-r+i`. Later rows then have zero entries on the columns
used in Euclid's loop. After the sweep, primitivity forces a positive
unit pivot. This permits immediate clearing of the remaining entries
of the row in place of a separate final triangular solve.

A Euclidean quotient is applied to both working arrays before the
next division. No Bézout-coefficient, gcd, rank or HNF oracle is used.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

variable {r n : ℕ}

structure State (r n : ℕ) where
  A : Grid r n
  U : Grid n n

/-- A scalar instruction for each entry of one row. -/
abbrev Op (n : ℕ) := (Fin n → ℤ) → Fin n → Run ℤ

def change (op : Op n) (S : State r n) : Run (State r n) :=
  let A := Run.dense fun i ↦ op (S.A.row i)
  let U := Run.dense fun i ↦ op (S.U.row i)
  Run.seq A (Run.seq U (Run.control 4 ⟨A.val,U.val⟩))

def negate (z : ℤ) (p : Fin n) : Op n := fun v k ↦
  Run.seq (Run.control 2 ()) (if k = p then Run.sub z (v p) else Run.load (v k))

/-- Right-multiply a column pair by the unimodular step sending (x,y)
to (y,x−qy), where q is supplied by the integer division. -/
def exchange (p j : Fin n) (q : ℤ) : Op n := fun v k ↦
  Run.seq (Run.control 4 ()) <|
    if k = p then Run.load (v j)
    else if k = j then
      let t := Run.mul (v j) q
      Run.seq t (Run.sub (v p) t.val)
    else Run.load (v k)

/-- Clear all nonpivot columns simultaneously using the unit pivot. -/
def shear (p : Fin n) (c : Fin n → ℤ) : Op n := fun v k ↦
  Run.seq (Run.control 2 ()) <|
    if k = p then Run.load (v p)
    else
      let t := Run.mul (v p) (c k)
      Run.seq t (Run.sub (v k) t.val)

def normalize (z : ℤ) (i : Fin r) (p : Fin n) (S : State r n) : Run (State r n) :=
  let test := Run.lt (S.A i p) z
  Run.seq test (Run.seq (Run.control 4 ())
    (if test.val then change (negate z p) S else Run.control 4 S))

/-- A while loop on the two nonnegative pivot registers. The termination
measure is a proof annotation, never a loop counter or numerical input. -/
def euclid (p j : Fin n) (x y : ℤ) (S : State r n) : Run (State r n) :=
  let z := Run.sub y y
  let test := Run.lt z.val y
  Run.seq z (Run.seq test (Run.seq (Run.control 8 ()) <|
    if _hy : test.val then
      let d := Run.divMod x y
      let move := change (exchange p j d.val.1) S
      Run.seq d (Run.seq move (euclid p j y d.val.2 move.val))
    else Run.control 4 S))
termination_by y.natAbs
decreasing_by
  have h : 0 < y := by
    change decide (y-y < y) = true at _hy
    simpa using _hy
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg x h.ne')
    (Int.emod_lt_of_pos x h)

def merge (z : ℤ) (i : Fin r) (p j : Fin n) (S : State r n) : Run (State r n) :=
  let a := normalize z i j S
  Run.seq a (euclid p j (a.val.A i p) (a.val.A i j) a.val)

def pass (z : ℤ) (i : Fin r) (p j : Fin n) (S : State r n) : Run (State r n) :=
  Run.seq (Run.control 12 ()) (if j < p then merge z i p j S else Run.control 4 S)

/-- The list is the index loop over the columns of the arrays. -/
def sweep (z : ℤ) (i : Fin r) (p : Fin n) : List (Fin n) → State r n → Run (State r n)
  | [], S => Run.control 4 S
  | j :: l, S =>
    let a := pass z i p j S
    Run.seq a (sweep z i p l a.val)

def place (h : r ≤ n) (i : Fin r) : Fin n := ⟨n-r+i.val,by omega⟩

def stage (h : r ≤ n) (z : ℤ) (i : Fin r) (S : State r n) : Run (State r n) :=
  let p := place h i
  let a := normalize z i p S
  let b := sweep z i p (List.finRange n) a.val
  Run.seq a (Run.seq b (change (shear p (b.val.A.row i)) b.val))

/-- At iteration t the previous t rows are already in final form.
The end test, subtraction, pivot index and outer loop control are charged. -/
def stages (h : r ≤ n) (z : ℤ) (S : State r n) : ℕ → Run (State r n)
  | 0 => Run.control 4 S
  | t+1 =>
    let a := stages h z S t
    Run.seq a (Run.seq (Run.control 16 ()) <|
      if ht : t < r then stage h z ⟨r-(t+1),by omega⟩ a.val
      else Run.control 4 a.val)

def algorithm (Q : Grid r n) (hr : 1 ≤ r) (h : r ≤ n) : Run (Grid n n) :=
  let z := zeroOf Q hr (hr.trans h)
  let a := search Q z.val ∅
  Run.seq z (Run.seq a <| match a.val with
    | none => identity n z.val z.val
    | some (i,j) =>
      let o := unitOf (Q i j)
      let I := identity n z.val o.val
      let b := stages h z.val ⟨Q,I.val⟩ r
      Run.seq o (Run.seq I (Run.seq b (Run.control 4 b.val.U))))

/-- The horizontal concatenation [0 | I] with identity in the last r columns. -/
def target (r n : ℕ) : Grid r n :=
  Matrix.of fun i j ↦ if j.val = n-r+i.val then 1 else 0

/-- `Cap.content` is the gcd of the absolute determinants of all full
ordered column lists. Repetitions contribute zeros. Both the total work
and stored integer lengths have polynomial bounds for each fixed k. -/
def EuclideanHNF : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ {r n : ℕ} (Q : Grid r n) (hr : 1 ≤ r) (h : r ≤ n),
    r ≤ k → Cap.content Q = 1 →
    let a := algorithm Q hr h
    a.valid ∧ IsUnit a.val ∧ Q * a.val = target r n ∧
    a.ops + a.bitCost (n+2).size ≤ (n + length Q + 2)^d ∧
    a.storage ≤ (n + length Q + 2)^d

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
