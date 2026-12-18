module

public import GroupOptimization.Statements.IntegerTape
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# SchrijverSFM. Schrijver's submodular function minimization algorithm

The ground set is `Fin n`. An order maps a vertex to its zero-based rank. The value oracle
accepts an incidence mask in increasing vertex order. Internal geometry uses the function
normalized at the empty set. Each iteration replaces one active order, then reduces the
resulting convex combination. Different orders with the same greedy vector can give different
arcs. The exchange with zero displacement is therefore a genuine iteration.

The mathematical steps are those of Korte–Vygen §14.4, pp. 370–373. The execution contract
uses the sequential tapes of IntegerTape. It counts value calls and arithmetic separately, charges
all tape movement to the total work, and bounds the sizes of overwritten temporaries.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.SchrijverSFM

open scoped Classical

variable {n : ℕ}

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
abbrev ValueFunction (n : ℕ) := Finset (Fin n) → ℚ
abbrev Vector (n : ℕ) := Fin n → ℚ

def Submodular (f : ValueFunction n) : Prop :=
  ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B

def normalize (f : ValueFunction n) (A : Finset (Fin n)) : ℚ := f A - f ∅

def basePolyhedron (f : ValueFunction n) : Set (Vector n) :=
  {x | (∀ A : Finset (Fin n), ∑ v ∈ A, x v ≤ f A) ∧ ∑ v, x v = f Finset.univ}

/-- Marginal value at the rank of `v`, with all lower ranks already present. -/
def greedy (f : ValueFunction n) (o : Order n) (v : Fin n) : ℚ :=
  f (Finset.univ.filter fun u ↦ o u ≤ o v) - f (Finset.univ.filter fun u ↦ o u < o v)

def GreedyBases : Prop :=
  ∀ (n : ℕ) (f : ValueFunction n), Submodular f → f ∅ = 0 →
    ∀ o, greedy f o ∈ basePolyhedron f

/-- Nonzero coefficients index the active orders. -/
abbrev Mixture (n : ℕ) := Order n →₀ ℚ

def ConvexWeights (w : Mixture n) : Prop :=
  (∀ o ∈ w.support, 0 < w o) ∧ ∑ o ∈ w.support, w o = 1

def point (f : ValueFunction n) (w : Mixture n) (u : Fin n) : ℚ :=
  ∑ o ∈ w.support, w o * greedy f o u

/-- Carathéodory reduction on the hyperplane of coordinate sum `f(univ) - f(∅)`.
In dimension zero the unique empty order can carry unit weight. -/
def Reduces (f : ValueFunction n) (raw kept : Mixture n) : Prop :=
  ConvexWeights kept ∧ kept.support ⊆ raw.support ∧ point f kept = point f raw ∧
    AffineIndepOn ℚ (greedy f) (kept.support : Set (Order n)) ∧ kept.support.card ≤ max 1 n

def SupportReduction : Prop :=
  ∀ (n : ℕ) (f : ValueFunction n) (raw : Mixture n), ConvexWeights raw →
    ∃ kept, Reduces f raw kept

def interval (o : Order n) (s t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ o s < o v ∧ o v ≤ o t

/-- In the new order `v` occupies the old slot of `s`. The intervening vertices move one
slot to the right. This predicate is used for `o s < o v`. -/
def MovedBefore (o p : Order n) (s v : Fin n) : Prop :=
  ∀ u, (p u).val = if u = v then (o s).val
    else if o s ≤ o u ∧ o u < o v then (o u).val + 1 else (o u).val

def direction (s t u : Fin n) : ℚ :=
  (if u = t then 1 else 0) - (if u = s then 1 else 0)

structure Exchange (n : ℕ) where
  moved : Fin n → Order n
  share : Fin n → ℚ
  delta : ℚ

/-- KV Lemma 14.21. On the interval `(s,t]`, column `v` is the change in the greedy
vector on moving `v` immediately before `s`. Positive diagonals give a triangular solve
in decreasing rank, with right-hand side the unit vector at `t`. A zero column gives
a unit share on that moved order and displacement zero. -/
def Triangular (f : ValueFunction n) (o : Order n) (s t : Fin n) (e : Exchange n) : Prop :=
  let I := interval o s t
  let col := fun v u ↦ greedy f (e.moved v) u - greedy f o u
  (∀ v ∈ I, MovedBefore o (e.moved v) s v ∧ 0 ≤ col v v ∧
    (∀ u, u ≠ v → col v u ≤ 0) ∧ (∀ u, o u < o s ∨ o v < o u → col v u = 0)) ∧
  ((e.delta = 0 ∧ ∃ v ∈ I, (∀ u, col v u = 0) ∧
      ∀ w ∈ I, e.share w = if w = v then 1 else 0) ∨
   (0 < e.delta ∧ ∃ κ : Fin n → ℚ,
      (∀ v ∈ I, 0 < col v v ∧ 0 ≤ κ v ∧ e.share v = e.delta * κ v ∧
        κ v * col v v + ∑ w ∈ I.filter (fun w ↦ o v < o w), κ w * col w v =
          (if v = t then 1 else 0)) ∧ e.delta * (∑ v ∈ I, κ v) = 1)) ∧
  (∀ v ∈ I, 0 ≤ e.share v) ∧ (∑ v ∈ I, e.share v) = 1 ∧
  ∀ u, (∑ v ∈ I, e.share v * col v u) = e.delta * direction s t u

def TriangularExchange : Prop :=
  ∀ (n : ℕ) (f : ValueFunction n), Submodular f → ∀ o s t, o s < o t →
    ∃ e, Triangular f o s t e

/-! ## Choice of pivot and termination -/

def Arc (w : Mixture n) (u v : Fin n) : Prop := ∃ o ∈ w.support, o u < o v

/-- Shortest path length from any positive vertex in the union of active orders. The
sentinel `n` means unreachable, since a shortest path is simple. Length zero is allowed. -/
def distance (f : ValueFunction n) (w : Mixture n) (v : Fin n) : ℕ :=
  sInf (insert n {k : ℕ | ∃ path : Fin (k + 1) → Fin n,
    0 < point f w (path 0) ∧ path (Fin.last k) = v ∧
    ∀ j : Fin k, Arc w (path j.castSucc) (path j.succ)})

def unreachable (f : ValueFunction n) (w : Mixture n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ distance f w v = n

def Terminal (f : ValueFunction n) (w : Mixture n) : Prop :=
  ∀ v, point f w v < 0 → v ∈ unreachable f w

/-- Maximize (distance, vertex ID) among reachable negative targets, then maximize the
predecessor ID on a shortest path, then the interval length among active orders. -/
def Pivot (f : ValueFunction n) (w : Mixture n) (s t : Fin n) (o : Order n) : Prop :=
  let d := distance f w
  point f w t < 0 ∧ d t < n ∧
    (∀ v, point f w v < 0 → d v < n → d v < d t ∨ (d v = d t ∧ v ≤ t)) ∧
    Arc w s t ∧ d s + 1 = d t ∧ (∀ u, Arc w u t → d u + 1 = d t → u ≤ s) ∧
    o ∈ w.support ∧ o s < o t ∧
    ∀ p ∈ w.support, (interval p s t).card ≤ (interval o s t).card

/-- Redistribute mass `a` of the selected order onto its moved orders. Addition combines
coincident orders and zero coefficients disappear from the support. -/
def redistribute (w : Mixture n) (o : Order n) (s t : Fin n) (e : Exchange n)
    (a : ℚ) : Mixture n :=
  w - Finsupp.single o a +
    ∑ v ∈ interval o s t, Finsupp.single (e.moved v) (a * e.share v)

/-- Step 5. For positive delta the displacement is `min (w o * delta) (-x t)`.
In a zero-column exchange the entire selected weight moves at zero displacement. -/
def Iteration (f : ValueFunction n) (w next : Mixture n) : Prop :=
  ∃ s t o e, Pivot f w s t o ∧ Triangular f o s t e ∧
    let a := if e.delta = 0 then w o else min (w o) (-point f w t / e.delta)
    let raw := redistribute w o s t e a
    ConvexWeights raw ∧ Reduces f raw next ∧
      (∀ u, point f next u = point f w u + a * e.delta * direction s t u) ∧
      (point f next t < 0 → o ∉ next.support)

/-- Every nonterminal convex combination admits the prescribed pivot, redistribution and
support reduction, including when the new and old base points coincide. -/
def Progress : Prop :=
  ∀ (n : ℕ) (f : ValueFunction n) (w : Mixture n),
    Submodular f → f ∅ = 0 → ConvexWeights w → ¬ Terminal f w → ∃ next, Iteration f w next

/-- KV Theorem 14.20. The stopping set is tight and minimizes the set function. -/
def TerminalOptimality : Prop :=
  ∀ (n : ℕ) (f : ValueFunction n) (w : Mixture n),
    Submodular f → f ∅ = 0 → ConvexWeights w → Terminal f w →
      let X := unreachable f w
      point f w ∈ basePolyhedron f ∧ (∑ v ∈ X, point f w v) = f X ∧ ∀ A, f X ≤ f A

/-- Vygen's bound (KV Lemma 14.22) on every legal prefix, including ties in the choice of
maximizing order. The initial order may be any permutation. -/
def IterationBound : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (f : ValueFunction n), Submodular f → f ∅ = 0 →
    ∀ (k : ℕ) (w : Fin (k + 1) → Mixture n) (o : Order n), w 0 = Finsupp.single o 1 →
      (∀ i : Fin k, Iteration f (w i.castSucc) (w i.succ)) → k ≤ c * (n + 1) ^ 5

/-! ## Value calls, tape checkpoints and rational sizes -/

/-- Tape 0 of the bit store holds the unary ground-set size. The request is the mask at
cells `0,...,n-1` of bit tape 1. The answer is written under the head on rational tape 0. -/
def request (n : ℕ) (s : IntegerTape.Store) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ (s.bit 1).cell v.val

def reply (f : ValueFunction n) (s : IntegerTape.Store) : IntegerTape.Store :=
  s.putRat 0 (f (request n s))

/-- Label 0 is the sole value service. Scanning the mask and writing the answer are charged
in the trace. IntegerTape adds the entry and return. Ordinary caller steps use oracle parameter
`none`, so all access to the set function goes through this interface. -/
def valueCall (f : ValueFunction n) : IntegerTape.Calls ℕ :=
  fun label s t z ↦ label = 0 ∧ z = reply f s ∧
    t = List.replicate n (.base .tick) ++ [.base (.store (f (request n s)))]

/-- Counting all subroutine entries bounds the number of value evaluations, including
repeated evaluations of one set. -/
def entries (t : IntegerTape.Trace) : ℕ :=
  t.countP fun | .base .enter => true | _ => false

def arithmetic (t : IntegerTape.Trace) : ℕ :=
  t.countP fun | .base (.field ..) | .base (.comparison ..) | .divmod .. => true | _ => false

/-- KV's per-iteration arithmetic and value-call counts. Sequential tape moves and control
also contribute to the independent bound on the length of the entire execution. -/
def phaseCost (c n : ℕ) (t : IntegerTape.Trace) : Prop :=
  arithmetic t ≤ c * (n + 1) ^ 3 ∧ entries t ≤ c * (n + 1) ^ 2

/-- Tape 1 holds the support count, tape 2 the positive weights, tape 3 the rank
permutations row by row, and tape 4 the current point. Rows may be numbered in any order. -/
def displays (f : ValueFunction n) (w : Mixture n) (z : IntegerTape.Store) : Prop :=
  (z.rat 1).cell 0 = (w.support.card : ℚ) ∧
    (∀ v : Fin n, (z.rat 4).cell v.val = point f w v) ∧
    ∃ row : Fin w.support.card ≃ ↥w.support, ∀ j,
      let o := (row j).val
      (z.rat 2).cell j.val = w o ∧
        ∀ v : Fin n, (z.rat 3).cell (j.val * n + v.val) = ((o v).val : ℚ)

/-- One positive integer clears every active coefficient and every coordinate of the point.
The integer itself is a proof witness. -/
def CommonDenominator (f : ValueFunction n) (w : Mixture n) (D : ℕ) : Prop :=
  0 < D ∧ (∀ o ∈ w.support, (w o).den ∣ D) ∧ ∀ v, (point f w v).den ∣ D

/-- For `|f(A)| ≤ K(n+1)`, the bit length of an integer minor of the augmented greedy
vectors, or of the triangular exchange columns, is O(n(log(n+1) + log(K+1))). -/
def increment (c K n : ℕ) : ℕ := c * (n + 1) * ((n + 2).size + (K + 2).size)

abbrev IntegralOracle (n : ℕ) := Finset (Fin n) → ℤ

def values (F : IntegralOracle n) : ValueFunction n := fun A ↦ (F A : ℚ)

def LinearlyBounded (K : ℕ) (F : IntegralOracle n) : Prop :=
  ∀ A, (F A).natAbs ≤ K * (n + 1)

/-- One minimum-ratio elimination from dependent support. The integral affine dependence
has coefficients of minor-bounded size. Choosing a positive coefficient at a minimum ratio
drops its order and multiplies the old common denominator by at most that coefficient. -/
def IntegralElimination : Prop :=
  ∃ c : ℕ, ∀ (n K : ℕ) (F : IntegralOracle n), LinearlyBounded K F →
    let f := values F
    ∀ (w : Mixture n) (D : ℕ), ConvexWeights w → CommonDenominator f w D →
      ¬ AffineIndepOn ℚ (greedy f) (w.support : Set (Order n)) →
      ∃ (a : Order n → ℤ) (p : Order n) (next : Mixture n),
        p ∈ w.support ∧ 0 < a p ∧ (∀ o ∈ w.support, (a o).natAbs.size ≤ increment c K n) ∧
        (∑ o ∈ w.support, a o) = 0 ∧ (∀ u, (∑ o ∈ w.support, a o * greedy f o u) = 0) ∧
        let τ := w p / (a p : ℚ)
        (∀ o ∈ w.support, 0 < a o → τ ≤ w o / (a o : ℚ)) ∧
        (∀ o ∈ w.support, next o = w o - τ * a o) ∧
        next.support ⊆ w.support ∧ p ∉ next.support ∧ ConvexWeights next ∧
        point f next = point f w ∧ CommonDenominator f next (D * (a p).natAbs)

/-- A history on the actual caller execution. Clocks count IntegerTape events and refer to states
after initialization and after each complete exchange and support reduction. Starting with
denominator one, each iteration acquires a factor of bounded bit length. This includes the
reduction to independent support, whose final coefficients can be read from one affine minor.
For fixed `K` the accumulated length is O(n^6 log(n+2)). -/
def Checkpoints (p : IntegerTape.Code ℕ) (f : ValueFunction n) (t : IntegerTape.Trace)
    (X : Finset (Fin n)) (c K : ℕ) : Prop :=
  let g := normalize f
  let input := IntegerTape.initial [n] []
  ∃ (k : ℕ) (w : Fin (k + 1) → Mixture n) (clock D : Fin (k + 1) → ℕ),
    k ≤ c * (n + 1) ^ 5 ∧ StrictMono clock ∧
    (∃ o, w 0 = Finsupp.single o 1) ∧ D 0 = 1 ∧
    Terminal g (w (Fin.last k)) ∧ X = unreachable g (w (Fin.last k)) ∧
    phaseCost c n (t.take (clock 0)) ∧ phaseCost c n (t.drop (clock (Fin.last k))) ∧
    (∀ i, clock i ≤ t.length ∧ CommonDenominator g (w i) (D i) ∧
      (D i).size ≤ 1 + i.val * increment c K n ∧
      ∃ stack z, IntegerTape.Reach none (valueCall f) [some p] input (t.take (clock i)) stack z ∧
        displays g (w i) z) ∧
    ∀ i : Fin k, Iteration g (w i.castSucc) (w i.succ) ∧
      phaseCost c n ((t.drop (clock i.castSucc)).take (clock i.succ - clock i.castSucc)) ∧
      ∃ q : ℕ, 0 < q ∧ D i.succ = D i.castSucc * q ∧ q.size ≤ increment c K n ∧
        (D i.succ).size ≤ (D i.castSucc).size + increment c K n

/-- Actual entry stores for the value service in this caller. -/
def ValueSite (p : IntegerTape.Code ℕ) (f : ValueFunction n) (input s : IntegerTape.Store) : Prop :=
  ∃ k t rest, IntegerTape.Reach none (valueCall f) [some p] input t k s ∧
    IntegerTape.step none s k = .call 0 rest

/-- Installing an evaluator gives a closed IntegerTape program. On the caller's requests the
evaluator reads the mask, returns the specified value and restores the caller's other state.
Its running time `γ` and write-size allowance `b` are charged in the linked bounds. -/
def Linked (p : IntegerTape.Code ℕ) (f : ValueFunction n) (input : IntegerTape.Store)
    (answer : IntegerTape.Word × List ℚ) (work calls bits : ℕ) : Prop :=
  ∀ (eval : IntegerTape.Program) (γ b : ℕ),
    (∀ s, ValueSite p f input s → ∃ t, IntegerTape.Executes eval s t (reply f s) ∧
      t.length ≤ γ ∧ IntegerTape.WritesFit t b) →
    IntegerTape.ReturnsWithin (IntegerTape.link (fun _ ↦ eval) p) input
      (work + calls * γ) (max bits b) (· = answer)

/-- KV Theorem 14.23 for integral, linearly bounded value oracles. One caller handles every
ground set, including the empty set. The linear bound and its coefficient are used only in
the size estimates. The emitted tag is the minimizing membership mask in vertex order.
Normalization permits any value at the empty set. -/
def SchrijverMinimization : Prop :=
  ∃ (p : IntegerTape.Code ℕ) (c degree : ℕ), ∀ (n K : ℕ) (F : IntegralOracle n),
    let f := values F
    Submodular f → LinearlyBounded K F →
    let input := IntegerTape.initial [n] []
    let work := c * (n + 1) ^ degree
    let bits := c * (n + (K + 1).size + 2) ^ degree
    ∃ (t : IntegerTape.Trace) (z : IntegerTape.Store) (X : Finset (Fin n)),
      IntegerTape.Runs none (valueCall f) p input t z ∧ IntegerTape.Within input t work bits ∧
      arithmetic t ≤ c * (n + 1) ^ 8 ∧ entries t ≤ c * (n + 1) ^ 7 ∧
      z.result = (List.ofFn (fun v : Fin n ↦ decide (v ∈ X)), []) ∧
      (∀ A, F X ≤ F A) ∧ Checkpoints p f t X c K ∧
      Linked p f input z.result t.length (entries t) bits

/-- Greedy base feasibility, the triangular exchange, reduction to independent support,
the stopping certificate, Vygen's iteration bound, and the costed oracle algorithm. -/
def Statement : Prop :=
  GreedyBases ∧ TriangularExchange ∧ SupportReduction ∧ IntegralElimination ∧ Progress ∧
    TerminalOptimality ∧ IterationBound ∧ SchrijverMinimization

end GroupOptimization.SchrijverSFM
