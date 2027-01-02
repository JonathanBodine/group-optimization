module

public import Challenges.DeltaModularIP.Optimization
public import Challenges.DeltaModularIP.Regularity
public import Challenges.DeltaModularIP.Approximation

/-!
# Bases, narrow boxes and interfaces (Sections 2–4)
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E : Type} [Fintype E] {n r s : ℕ}

/-! ## Bases and minors -/

/-- Lemma 2.4 (Charts and small bases). Bound each entry of an integral matrix
in absolute value, including rectangular matrices with no rows or no columns. -/
def EntriesAtMost {I J : Type} (A : Matrix I J ℤ) (D : ℕ) : Prop :=
  ∀ i j, (A i j).natAbs ≤ D

/-- Lemma 2.5(ii) (Projections, sections and reduction modulo a prime). The ordered basis set I
admits a chart whose entries all have reduced denominators prime to p. -/
def PrimeChart (p : ℕ) (L : RationalSpace E) (I : Fin r ↪ E) : Prop :=
  BasisSet L (Set.range I) ∧
    ∃ Φ, Chart L I Φ ∧ PrimeToDenominators p Φ

/-- Lemma 2.7 (Lattice bases and equations with small entries). The h new columns extend any
prescribed lattice basis. In the case U = 0 the new columns themselves must satisfy the sharper
bound μ(R). -/
def SmallExtension (U R : RationalSpace E)
    (Y : Matrix E (Fin (finrank ℚ R - finrank ℚ U)) ℤ) : Prop :=
  let h := finrank ℚ R - finrank ℚ U
  EntriesAtMost Y (μ U - 1 + h * μ R) ∧
  (∀ {k : ℕ} (Φ : Matrix E (Fin k) ℤ), LatticeBasis Φ U → LatticeBasis (Φ.fromCols Y) R) ∧
  (U = ⊥ → LatticeBasis Y R ∧ EntriesAtMost Y (μ R))

/-- Lemma 2.7 (Lattice bases and equations with small entries). Equations for Z inside R,
surjective on the full lattice of R. For rational x in R they detect membership in Z modulo
every positive integer t. -/
def SmallEquations (Z R : RationalSpace E)
    (F : Matrix (Fin (finrank ℚ R - finrank ℚ Z)) E ℤ) : Prop :=
  let h := finrank ℚ R - finrank ℚ Z
  EntriesAtMost F (μ R - 1 + h * μ Z) ∧ Z = R ⊓ kernel F ∧
  (∀ ξ, ∃ y ∈ lattice R, F *ᵥ y = ξ) ∧
  ∀ x ∈ R, ∀ t : ℕ, 1 ≤ t →
    ((∃ z ∈ Z, ∃ w : E → ℤ, x = z + fun i ↦ (t : ℚ) * w i) ↔
    ∃ ξ : Fin h → ℤ, overQ F *ᵥ x = fun i ↦ (t : ℚ) * ξ i)

/-! ## Proximity and narrow boxes -/

/-- Lemma 2.8 (Narrow boxes), Lemma 2.9 (Narrow boxes from a circuit bound) and Corollary 1.4. The
two ways to record a reduction are `keep` for the original profit and `save w` for zero profit
with direction w. Feasibility is independent of the profit. The direction must solve the original
problem from every feasible point of the subbox. -/
def Box.Narrowing (B : Box n) (L : RationalSpace (Fin n)) (W : ℕ) (ℓ u : Fin n → ℤ)
    (keep : Prop) (save : (Fin n → ℤ) → Prop) : Prop :=
  ℓ ≤ u ∧ IP.Within B.lower B.upper ℓ ∧ IP.Within B.lower B.upper u ∧
    (∀ i, u i - ℓ i ≤ (W : ℤ)) ∧
    let B' := { B with lower := some ∘ ℓ, upper := some ∘ u }
    ((∃ y, B'.Feasible L y) ↔ ∃ y, B.Feasible L y) ∧
    ((keep ∧ ∀ y, B'.Correct L (.optimal y) → B.Correct L (.optimal y)) ∨
      ∃ w, save w ∧ w ∈ lattice L ∧ label B.labels w = 0 ∧ 0 < B.profit ⬝ᵥ w ∧
        IP.Recedes B.lower B.upper w ∧
        ∀ y, B'.Feasible L y → B.Correct L (.unbounded y w))

/-- Lemmas 2.8 (Narrow boxes) and 2.9 (Narrow boxes from a circuit bound). The first bit says
whether a subbox is returned. If so, the two vectors give its finite endpoints and the reply bit
says whether to replace the profit by zero and save a direction. A false bit fills an unused
payload. The saved direction must work from every new feasible point. -/
def Box.Narrowed (B : Box n) (L : RationalSpace (Fin n)) (W : ℕ) (out : Value) : Prop :=
  (out = .pair (.bit false) (.bit false) ∧ B.Correct L .infeasible) ∨
  ∃ (ℓ u : Fin n → ℤ) (reply : Value),
    out = .pair (.bit true) (.pair (.pair (.integerVector ℓ) (.integerVector u)) reply) ∧
    B.Narrowing L W ℓ u (reply = .pair (.bit false) (.bit false))
      (fun w ↦ reply = .pair (.bit true) (.integerVector w))

namespace Box

variable (B : Box n) (L : RationalSpace (Fin n))

/-- Lemma 2.9 (Narrow boxes from a circuit bound). Relax integrality and drop the label
constraint. The rational direction space is extended to its real span, so x can be any real LP
optimum. -/
def Relaxation (x : Fin n → ℝ) : Prop :=
  (fun i ↦ x i - B.y₀.val i) ∈
      Submodule.span ℝ (Set.range fun y : L ↦ fun i ↦ (y.val i : ℝ)) ∧
    GroupConstrainedIP.RealIntervals B.lower B.upper x

/-- Lemma 2.9 (Narrow boxes from a circuit bound). The operation bound may use the value of c∞.
The bit bound uses only dimensions and input register lengths, including that of c∞. -/
def CircuitNarrowing (q : Program) (d e g cInf : ℕ) (A : Presentation n r) : Prop :=
  let input := start (.pair (B.problemInput A) (.rat cInf))
  ∃ t out, q.Exec input t out ∧ t.calls = 0 ∧
    t.time ≤ (n + r + cInf + 2)^d ∧ t.bits ≤ (n + r + input.width + 2)^e ∧
    B.Narrowed L (2 * (finrank ℚ L + g - 1) * cInf) out

end Box

/-! ## Row and kernel factors -/

namespace Interface

/-- Lemma 3.3 (Interface). The union of the coordinates of the row factors (false) or the kernel
factors (true). -/
def coordinates (F : EdgeSum n) (b : Bool) : Set (Fin n) :=
  {j | F.useKernel (F.coord.symm j).1 = b}

/-- Lemma 3.3 (Interface). Size up to constant factors in entries of the explicit input. Each
factor lists its coordinates, two matrices, block masks and terminal lists. -/
def inputSize (F : EdgeSum n) : ℕ :=
  ∑ i, let S := F.system i
       F.size i * (1 + S.m + S.v) + S.t * (1 + F.size i + S.v)

/-- Lemma 3.3 (Interface). Sparse output can be assembled by pairing or tabulating batches of
records. The first index identifies an empty batch (0), one record (1), two batches (2) or a
vector of batches (3). The empty payload is a false bit. -/
inductive Records : Value → Set Value → Prop
  | empty : Records (.pair (.idx 0) (.bit false)) ∅
  | single (x) : Records (.pair (.idx 1) x) {x}
  | append {x y A B} (hx : Records x A) (hy : Records y B) :
      Records (.pair (.idx 2) (.pair x y)) (A ∪ B)
  | vector {n : ℕ} {v : Fin n → Value} {A : Fin n → Set Value}
      (h : ∀ i, Records (v i) (A i)) : Records (.pair (.idx 3) (.vec n v)) (⋃ i, A i)

/-- Lemma 3.3 (Interface). Store each nonzero matrix entry with its row and column indices.
Absence means zero, so block diagonal sums do not require writing zero rectangles. -/
def matrixRecords {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Set Value :=
  {x | ∃ i j, A i j ≠ 0 ∧ x = .pair (.pair (.idx i.val) (.idx j.val)) (.rat (A i j))}

/-- Lemma 3.3 (Interface). After the four dimensions, five batches give the coordinate map ι,
M, P, block membership and signed nonzero terminals. Zero is implicit in the sparse output
because `Output` requires `TUBlocks.System`, which grounds every terminal list. -/
def SystemOutput (S : TUBlocks n) (ι : Fin n ↪ Fin r) (out : Value) : Prop :=
  ∃ cols rows vertices blocks terminals,
    out = .pair (.pair (.idx n) (.pair (.idx S.m) (.pair (.idx S.v) (.idx S.t))))
      (.pair cols (.pair rows (.pair vertices (.pair blocks terminals)))) ∧
    Records cols (Set.range fun j ↦ .pair (.idx j.val) (.idx (ι j).val)) ∧
    Records rows (matrixRecords S.M) ∧ Records vertices (matrixRecords S.P) ∧
    Records blocks {x | ∃ i j, j ∈ S.part i ∧ x = .pair (.idx i.val) (.idx j.val)} ∧
    Records terminals {x | ∃ i u ε, (S.Λ i).sign u = some ε ∧
      x = .pair (.pair (.idx i.val) (.idx u.val)) (.rat (ε : ℤ))}

/-- Lemma 3.3 (Interface). The two independent systems give the projections in the returned
coordinate orders and their direct sum is R. The packing bound is for the disjoint union of both
link graphs. -/
def Output (F : EdgeSum n) (R : RationalSpace (Fin n)) (K : ℕ) (out : Value) : Prop :=
  ∃ (size : Bool → ℕ) (ι : ∀ b, Fin (size b) ↪ Fin n)
    (S : ∀ b, TUBlocks (size b)) (v : Bool → Value),
    out = .pair (v false) (v true) ∧
    (∀ b, Set.range (ι b) = coordinates F b ∧ SystemOutput (S b) (ι b) (v b) ∧
      (S b).System ∧ (S b).Independent ∧
      (S b).space b = R.map (read ℚ (ι b)) ∧ μ ((S b).space b) ≤ 2^K) ∧
    (∀ x, x ∈ R ↔ ∀ b, (fun j ↦ x (ι b j)) ∈ (S b).space b) ∧
    (SignedGraph.disjointUnion fun b ↦ (S b).linkGraph).PackingAtMost K

end Interface

/-! ## Spaces along a tree -/

namespace Interface

variable (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n)

/-- Lemma 4.1 (Interface table rule). A point on S is stored with zeros outside S, so Qy, the
label and the profit use only the entries in S. Membership in the projected translate requires a
rational completion. No target label is imposed at this stage. -/
def Points (L : RationalSpace (Fin n)) (S : Set (Fin n)) : Set (Fin n → ℤ) :=
  {y | (∀ i ∉ S, y i = 0) ∧ (fun i : S ↦ (y i : ℚ) - B.y₀.val i) ∈ proj L S ∧
    (∀ i ∈ S, ∀ a, B.lower i = some a → a ≤ y i) ∧
    (∀ i ∈ S, ∀ a, B.upper i = some a → y i ≤ a)}

/-- Lemma 4.1 (Interface table rule). The pair under which a zero-extended point is stored. -/
def key (y : Fin n → ℤ) := (Q *ᵥ y, label B.labels y)

/-- Lemma 4.1 (Interface table rule). Store one point of largest profit per occurring pair,
allowing arbitrary tie breaking. Take P to be all projected points or just the kept choices. -/
def Best (P : Set (Fin n → ℤ)) (T : Finset (Fin n → ℤ)) : Prop :=
  ↑T ⊆ P ∧ Set.InjOn (key Q B) ↑T ∧
    ∀ y ∈ P, ∃ z ∈ T, key Q B z = key Q B y ∧ B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ z

/-- Lemma 4.1 (Interface table rule). Choose one stored point per part. Test rational
completability on the complement and concatenate by summing disjoint zero extensions. The new
key adds the selected interface values and the selected labels separately. -/
def Kept {k : ℕ} (S : Set (Fin n)) (T : Fin k → Finset (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {y | ∃ z : Fin k → Fin n → ℤ, (∀ j, z j ∈ T j) ∧
    let ξ := ∑ j, Q *ᵥ z j
    let Qbar := Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n)
    (overQ Q *ᵥ B.y₀.val - fun i ↦ (ξ i : ℚ)) ∈ LinearMap.range (overQ Qbar).mulVecLin ∧
    y = ∑ j, z j ∧ key Q B y = (ξ, ∑ j, label B.labels (z j))}

/-- Lemma 4.1 (Interface table rule). Store an integral point under its interface value
and the index of its label. The coordinates outside the part are zero. -/
def tableEntry (y : Fin n → ℤ) : Value :=
  .pair (.pair (.integerVector (Q *ᵥ y)) (.groupIndex B.labels.e (label B.labels y)))
    (.integerVector y)

/-- Lemma 4.1 (Interface table rule). The array lists every stored point exactly once. -/
def tableData (T : Finset (Fin n → ℤ)) (order : Fin T.card ≃ ↥T) : Value :=
  .vec T.card fun i ↦ tableEntry Q B (order i).val

/-- Lemma 4.1 (Interface table rule). Count the choices, initialize the empty table, then
prepare, test and process one candidate per iteration. -/
structure TableProgram where
  count : Program
  init : Program
  prepare : Program
  test : Program
  store : Program

/-- Lemma 4.1 (Interface table rule). Run the membership test on the request alone.
Carry the profit vector, current table and candidate through to the update. -/
def TableProgram.check (p : TableProgram) : Program :=
  .pair (.comp (.code (.rational (.prim .fst))) p.test) (.code (.rational (.prim .snd)))

/-- Lemma 4.1 (Interface table rule). One iteration of the table loop. The request gives
Q, the mask of S, the translate and the sum of the interface values. A true reply admits
the concatenation to the profit comparison. A false reply leaves the table unchanged. -/
def TableStep {k : ℕ} (p : TableProgram) (S : Set (Fin n)) (z : Fin k → Fin n → ℤ)
    (input : Value) (i : ℕ) (old new : Finset (Fin n → ℤ))
    (before : Fin old.card ≃ ↥old) (after : Fin new.card ≃ ↥new) (cost : Cost) : Prop :=
  let ξ := ∑ j, Q *ᵥ z j
  let y := ∑ j, z j
  let Qbar := Q.submatrix id (Subtype.val : ↥(Sᶜ) → Fin n)
  let request := start (.pair (.integerMatrix Q) (.pair (.mask S.toFinset)
    (.pair (.fractions B.y₀) (.integerVector ξ))))
  let state := tableData Q B old before
  let data := start (.pair (.integerVector B.profit) (.pair state (tableEntry Q B y)))
  ∃ (a b c : Cost) (keep : Bool),
    p.prepare.Exec (.pair input (.pair (.idx i) state)) a (.pair request data) ∧
    p.check.Exec (.pair request data) b (.pair (.bit keep) data) ∧
    (keep = true ↔ (overQ Q *ᵥ B.y₀.val - fun j ↦ (ξ j : ℚ)) ∈
      LinearMap.range (overQ Qbar).mulVecLin) ∧
    p.store.Exec (.pair (.bit keep) data) c (tableData Q B new after) ∧
    cost = a.join (b.join c) ∧
    if keep then Best Q B (insert y (↑old : Set (Fin n → ℤ))) new else new = old

/-- Lemma 4.1 (Interface table rule). Unfold the execution of
`loop count init (comp prepare (comp check store))` with the charges of `Program.Exec.loop`.
The child masks give S. Adding the stored labels via the group table needs neither the
coordinate labels nor the target. The program computes the order witnessed by `choices`.
There is one empty tuple for zero parts and no tuple if any child table is empty. Only work
uses table sizes. Register lengths use dimensions and the largest initial register width. -/
def TableRun {k : ℕ} (p : TableProgram) (d e : ℕ) (S : Set (Fin n))
    (parts : Fin k → Set (Fin n)) (T : Fin k → Finset (Fin n → ℤ))
    (order : ∀ j, Fin (T j).card ≃ ↥(T j)) : Prop :=
  let children := Value.vec k fun j ↦
    .pair (.mask (parts j).toFinset) (tableData Q B (T j) (order j))
  let input := start (.pair (.integerMatrix Q) (.pair (.fractions B.y₀)
    (.pair (.integerVector B.profit) (.pair (.fixedTable B.labels.e) children))))
  let m := ∏ j, (T j).card
  let dim := n + r + k + B.labels.m
  ∃ (choices : Fin m ≃ (∀ j, ↥(T j))) (U : ℕ → Finset (Fin n → ℤ))
      (rows : ∀ i, Fin (U i).card ≃ ↥(U i)) (a b : Cost) (steps : Fin m → Cost),
    let total := a.join (b.join (.many steps))
    p.count.Exec input a (.idx m) ∧
    p.init.Exec input b (tableData Q B (U 0) (rows 0)) ∧ U 0 = ∅ ∧
    (∀ i : Fin m, TableStep Q B p S (fun j ↦ (choices i j).val) input i.val
      (U i.val) (U (i.val + 1)) (rows i.val) (rows (i.val + 1)) (steps i)) ∧
    total.calls = 0 ∧ total.time ≤ (dim + (∑ j, (T j).card) + 2)^d ∧
    total.bits ≤ (dim + input.width + 2)^e ∧ Best Q B (Kept Q B S T) (U m)

variable (L : RationalSpace E) (y₀ : E → ℚ) (S : Set E)

/-- Lemma 4.2 (Counting interface values). Values Q_S y of the integral points of the projected
affine space in the specified intervals. -/
def values (Q : Matrix (Fin r) E ℤ) (ℓ u : S → ℤ) : Set (Fin r → ℤ) :=
  {ξ | ∃ y : S → ℤ, (fun i ↦ (y i : ℚ) - y₀ i) ∈ proj L S ∧ ℓ ≤ y ∧ y ≤ u ∧
    Q.submatrix id Subtype.val *ᵥ y = ξ}

/-- Lemma 4.2 (Counting interface values). The full rational fiber, before imposing the box or
integrality. -/
def fiber (Q : Matrix (Fin r) E ℤ) (ξ : Fin r → ℚ) : Set (S → ℚ) :=
  {x | (fun i ↦ x i - y₀ i) ∈ proj L S ∧ overQ (Q.submatrix id Subtype.val) *ᵥ x = ξ}

/-- Lemma 4.2 (Counting interface values). Enumerate the integral tuples between the row minima
and maxima on the box. Charge one linear solve per tuple, even for the unique empty tuple. -/
def tuples {k : ℕ} (A : Matrix (Fin k) S ℤ) (ℓ u : S → ℤ) : Finset (Fin k → ℤ) :=
  Finset.Icc (fun i ↦ ∑ j, min (A i j * ℓ j) (A i j * u j))
    (fun i ↦ ∑ j, max (A i j * ℓ j) (A i j * u j))

/-- Lemma 4.2 (Counting interface values). The solution set of the selected equations on
the projected translate, with τ as right-hand side. -/
def solutions {k : ℕ} (A : Matrix (Fin k) S ℤ) (τ : Fin k → ℤ) : Set (S → ℚ) :=
  {x | (fun i ↦ x i - y₀ i) ∈ proj L S ∧ overQ A *ᵥ x = fun i ↦ (τ i : ℚ)}

/-- Lemma 4.2 (Counting interface values). In `((n, Q), (indices, Q'))`, `indices[j]` gives the
position of coordinate `col j` in `coord` order. The size `n` is explicit even if Q has no rows. -/
def equationInput {m : ℕ} {S : Set E} (Q : Matrix (Fin r) E ℤ) (Q' : Matrix (Fin s) S ℤ)
    (coord : Fin n ≃ E) (col : Fin m ≃ S) : Value :=
  .pair (.pair (.idx n) (.integerMatrix (Q.submatrix id coord)))
    (.pair (.vec m fun j ↦ .idx (coord.symm (col j).val).val)
      (.integerMatrix (Q'.submatrix id col)))

/-- Lemma 4.2 (Counting interface values). Run `pick` on `start equations` alone. Pair the selected
row indices of Q' with `start (equations, (fractions y, (lower, upper)))` for enumeration. -/
def selectRows (pick : Program) : Program :=
  let equations := Code.pair (.prim .fst) (.comp (.prim .snd) (.prim .fst))
  let copy := Code.pair (.prim .fst) (.prim .snd)
  .pair (.comp (.code (.rational equations)) pick) (.code (.rational copy))

/-- Lemma 4.2 (Counting interface values). For each tuple τ, in any order, the solver receives
`start (equations, (rows, (fractions y, integerVector τ)))` with the translate in `coord` order
and τ in the order of `rows`. The generic reply `(false, false)` requires an empty solution set.
For `(true, fractions x)`, `x.val ∘ col.symm` converts Q' column order back to S. -/
def ListingRun {m k : ℕ} {S : Set E} (pick enumerate solve : Program) (d e : ℕ)
    (Q : Matrix (Fin r) E ℤ) (Q' : Matrix (Fin s) S ℤ) (coord : Fin n ≃ E) (col : Fin m ≃ S)
    (I : Fin k ↪ Fin s) (y : IP.Fractions n) (ℓ u : S → ℤ)
    (ts : Finset (Fin k → ℤ)) (systems : (Fin k → ℤ) → Set (S → ℚ)) : Prop :=
  let equations := equationInput Q Q' coord col
  -- Only the enumerator needs the box endpoints, both in Q' column order.
  let ends := Value.pair (.integerVector (ℓ ∘ col)) (.integerVector (u ∘ col))
  let data := Value.pair equations (.pair (.fractions y) ends)
  -- This encoding stores the index unit as the length of a one-entry vector.
  -- The setup cost includes unpacking it into `start data` before row selection.
  let input := Value.pair (.rat 1) (.vec 1 fun _ ↦ data)
  let len := Code.comp (.prim .snd) (.prim .len)
  let zero := Code.comp (.pair len len) (.prim .sub)
  let entry := Code.comp (.pair (.prim .snd) zero) (.prim .get)
  let unpack := Program.code (.rational (.pair (.pair len (.prim .fst)) entry))
  let rows := Value.vec k fun i ↦ .idx (I i).val
  let batch := Program.tab (.code (.rational (.prim .len)))
    (.comp (.code (.rational (.prim .get))) solve)
  ∃ (order : Fin ts.card ≃ ↥ts) (reply : Fin ts.card → Value) (setup a b c : Cost),
    let requests := Value.vec ts.card fun i ↦
      start (.pair equations (.pair rows (.pair (.fractions y) (.integerVector (order i).val))))
    -- Charge unpacking, row selection, enumeration and one solve per request.
    let total := setup.join (a.join (b.join c))
    unpack.Exec input setup (start data) ∧
    (selectRows pick).Exec (start data) a (.pair rows (start data)) ∧
    enumerate.Exec (.pair rows (start data)) b requests ∧
    batch.Exec requests c (.vec ts.card reply) ∧ total.calls = 0 ∧
    total.time ≤ (n + r + s + ts.card + 2)^d ∧
    total.bits ≤ (n + r + s + input.width + 2)^e ∧
    ∀ i,
      let X := systems (order i).val
      (reply i = .pair (.bit false) (.bit false) ∧ X = ∅) ∨
      ∃ x : IP.Fractions m, reply i = .pair (.bit true) (.fractions x) ∧ x.val ∘ col.symm ∈ X

end Interface

end GroupOptimization.DeltaModularIP
