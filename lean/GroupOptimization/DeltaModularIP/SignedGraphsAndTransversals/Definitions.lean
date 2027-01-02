import Challenges.DeltaModularIP.Shared.Blocks
import Challenges.DeltaModularIP.Shared.Flows
import Challenges.DeltaModularIP.Shared.PackingGains
import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Tensors
import Challenges.DeltaModularIP.Shared.Words
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

/-!
# Signed graphs and transversals (Sections 11–14)

The definitions follow the four sections. The results begin with Lemma 11.1 below.
Definition 12.1 is `TraceTable.Exchange` in the shared signed graph definitions.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical

namespace SignedCycles

variable {V E I G : Type} {n m r v : ℕ}

/-! ## Section 11. TU blocks coupled through a signed graph -/

/-- Lemma 11.1. The bipartite support graph joins a basis column to each
nonbasis column with a nonzero entry in its row. -/
def ConnectedBlock (T : Matrix I E ℤ) (basis : I ↪ E) : Prop :=
  (SimpleGraph.fromRel fun x y ↦ y ∉ Set.range basis ∧
    ∃ i, basis i = x ∧ T i y ≠ 0).Connected

/-- Lemma 11.1. An ordered difference occurs as a circuit image. -/
def Occurs [Fintype E] (T : Matrix I E ℤ) (P : Matrix V E ℚ) (a b : V → ℚ) : Prop :=
  ∃ z, Circuit (kernel T) z ∧ P *ᵥ (fun j ↦ (z j : ℚ)) = a - b

/-- Lemma 11.1. Only nonzero circuit images use points of the list. -/
def used [Fintype E] (T : Matrix I E ℤ) (P : Matrix V E ℚ) (L : Set (V → ℚ)) :=
  {a ∈ L | ∃ b ∈ L, a ≠ b ∧ (Occurs T P a b ∨ Occurs T P b a)}

/-- Lemma 11.2. Count the zero terminal as well when it is present. -/
def terminalCount (Λ : TerminalList v) := Λ.arity + if Λ.grounded then 1 else 0

/-- Lemma 11.2. A private row is assigned to its block, including rows of zeros. -/
def PrivateRows (S : TUBlocks n) (owner : Fin S.m → Fin S.t) : Prop :=
  ∀ u j, j ∉ S.part (owner u) → S.M u j = 0

/-- Lemma 11.2(i). Old columns and vertices come first. Unchanged blocks keep
their private rows up to permutation, and their coupling rows extend by zero. -/
def Unchanged (S : TUBlocks n) (S' : TUBlocks (n + m)) (ι : Fin S.v ↪ Fin S'.v)
    (o : Fin S.m → Fin S.t) (o' : Fin S'.m → Fin S'.t) (i : Fin S.t) (k : Fin S'.t) :
    Prop :=
  S'.part k = (S.part i).image (Fin.castAdd m) ∧
  (S'.Λ k).grounded = (S.Λ i).grounded ∧
  (∀ u, (S'.Λ k).sign (ι u) = (S.Λ i).sign u) ∧
  (∀ u ∉ Set.range ι, (S'.Λ k).sign u = none) ∧
  (∃ f : {u // o u = i} ≃ {u // o' u = k},
    ∀ u j, S'.M (f u) (Fin.castAdd m j) = S.M u j) ∧
  ∀ j ∈ S.part i, (∀ u, S'.P (ι u) (Fin.castAdd m j) = S.P u j) ∧
    ∀ u ∉ Set.range ι, S'.P u (Fin.castAdd m j) = 0

/-- Lemma 11.2(i). Each output block belongs to the old block it replaces.
Only blocks with more than three terminals may split. All output lists remain ungrounded.
Appendix F also gives disjoint sets of new vertices for different blocks and preserves
their individual exports. Theorem 11.3 uses these facts about the construction. -/
def Replaces (S : TUBlocks n) (S' : TUBlocks (n + m))
    (o : Fin S.m → Fin S.t) (o' : Fin S'.m → Fin S'.t) : Prop :=
  System S' ∧ PrivateRows S' o' ∧ (∀ k, terminalCount (S'.Λ k) ≤ 3) ∧
  (∀ k, (S'.Λ k).grounded = false) ∧
  ∃ (ι : Fin S.v ↪ Fin S'.v) (parent : Fin S'.t → Fin S.t),
    (∀ u, (ι u).val = u.val) ∧
    (∀ k j, Fin.castAdd m j ∈ S'.part k → j ∈ S.part (parent k)) ∧
    (∀ k u ε, (S'.Λ k).sign u = some ε →
      (∃ w, ι w = u ∧ (S.Λ (parent k)).sign w = some ε) ∨ (u ∉ Set.range ι ∧ ε = 1)) ∧
    ∀ i, terminalCount (S.Λ i) ≤ 3 →
      ∃ k, parent k = i ∧ (∀ l, parent l = i → l = k) ∧ Unchanged S S' ι o o' i k

/-- Lemma 11.2(ii). Set the new columns to zero in the kernel, and restrict
the row space to the old columns before comparing the minor ratio. -/
def HostSpaces (S : TUBlocks n) (S' : TUBlocks (n + m)) : Prop :=
  (∀ x, x ∈ S.space true ↔ Fin.append x (0 : Fin m → ℚ) ∈ S'.space true) ∧
  let R := (S'.space false).map (read ℚ (Fin.castAdd m))
  S.space false = R ∧ μ (S.space false) = μ R

/-- Theorem 11.3(ii). An explicit integral TU row basis, with coordinates
of the block followed by the trace coordinates. -/
structure PairBasis (E : Type) (k : ℕ) where
  rows : ℕ
  matrix : Matrix (Fin rows) (E ⊕ Fin k) ℤ

/-- Theorem 11.3(ii). This basis spans exactly the allowed coordinate-trace pairs. -/
def PairBasis.Describes {k : ℕ} (U : PairBasis E k) (allowed : (E → ℚ) → (Fin k → ℚ) → Prop) :=
  TU U.matrix ∧ LinearIndependent ℚ (overQ U.matrix).row ∧
  ∀ x t, Sum.elim x t ∈ row U.matrix ↔ allowed x t

/-- Theorem 11.3. Both bases accompany each block chart. The row indices record
which private rows of the output system belong to the block. -/
structure Description (S : TUBlocks n) (i : Fin S.t) where
  B : BlockChart S.v ↥(S.part i)
  index : Fin B.p → Fin S.m
  K : PairBasis ↥(S.part i) (B.r + 1)
  R : PairBasis ↥(S.part i) (if B.r = 2 then 3 else B.r)

/-- Theorem 11.3(i)–(ii). Check the two TU descriptions locally, before imposing
the coupling conditions. -/
def Description.Valid {S : TUBlocks n} {i : Fin S.t} (D : Description S i) : Prop :=
  D.B.Valid (S.Λ i) (S.coupling i) ∧
  (∀ u j, S.M (D.index u) j = if h : j ∈ S.part i then D.B.T u ⟨j, h⟩ else 0) ∧
  D.K.Describes (fun x ξ ↦ x ∈ kernel D.B.T ∧ ξ = D.B.kernelTrace x) ∧
  D.R.Describes (fun x t ↦ ∃ θ, D.B.RowAt x θ ∧ t = D.B.rowTrace θ)

/-- Theorem 11.3(ii). Combine the local descriptions. The transpose of Q reads
successive differences of signed terminal potentials, with zero at the ground. -/
def Charts (S : TUBlocks n) (D : ∀ i, Description S i) : Prop :=
  Function.Bijective (fun u : Σ i, Fin (D i).B.p ↦ (D u.1).index u.2) ∧
  (∀ i, (D i).Valid) ∧
  ∀ x : Fin n → ℚ, let y := fun i (j : ↥(S.part i)) ↦ x j
    (x ∈ S.space true ↔ (∀ i, y i ∈ kernel (D i).B.T) ∧
      (∑ i, (D i).B.contribution (y i)) = 0) ∧
    (x ∈ S.space false ↔ ∃ φ : Fin S.v → ℚ, ∀ i,
      (D i).B.RowAt (y i) ((overQ (differences (D i).B.a))ᵀ *ᵥ φ))

/-- Theorem 11.3. Print each block row in increasing column order. -/
def blockVector {F : Finset (Fin n)} (x : ↥F → ℤ) : Value :=
  .integerVector fun j : Fin F.card ↦ x (F.orderIsoOfFin rfl j)

/-- Theorem 11.3(ii). Print the TU basis with the trace last. -/
def PairBasis.output {k : ℕ} {F : Finset (Fin n)} (U : PairBasis ↥F k) : Value :=
  .vec U.rows fun u ↦ .pair (blockVector fun j ↦ U.matrix u (.inl j))
    (.integerVector fun j ↦ U.matrix u (.inr j))

/-- Theorem 11.3. Output the row and basis column indices, ordered terminals,
A and the two bases. The private T is read from the system at the row indices. -/
def Description.output {S : TUBlocks n} {i : Fin S.t} (D : Description S i) : Value :=
  .pair (.vec D.B.p fun u ↦ .pair (.idx (D.index u).val) (.idx (D.B.basis u).val.val))
    (.pair (.vec (D.B.r + 1) fun j ↦ .integerVector (D.B.a j))
      (.pair (.vec D.B.r fun u ↦ blockVector (D.B.A u)) (.pair D.K.output D.R.output)))

/-- Theorem 11.3. The input contains the two matrices and the column masks alone. -/
def chartInput (S : TUBlocks n) (P : Matrix (Fin S.v) (Fin n) ℤ) : Value :=
  .pair (.idx n) (.pair (.integerMatrix S.M) (.pair (.integerMatrix P)
    (.vec S.t fun i ↦ .mask (S.part i))))

/-- Theorem 11.3(iii). Vertex sets of components, including isolated vertices. -/
def components (S : TUBlocks n) : Finset (Finset (Fin S.v)) :=
  let H := S.linkGraph
  let adj := fun u v ↦ ∃ e, H.Joins e u v
  Finset.univ.image fun u ↦ Finset.univ.filter (Relation.ReflTransGen adj u)

/-- Theorem 11.3(iii). q_C counts the maximum packing of unbalanced cycles in C. -/
def packing (S : TUBlocks n) (C : Finset (Fin S.v)) : ℕ :=
  sSup {k | ∃ Z : Fin k → S.linkGraph.Cycle,
    (∀ j, (Z j).Unbalanced ∧ Set.range (Z j).vertex ⊆ ↑C) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (Z i).vertex) (Set.range (Z j).vertex)}

/-- Theorem 11.3(iii). Subtract η_C when C has an unbalanced cycle and no ground. -/
def exponent (S : TUBlocks n) (C : Finset (Fin S.v)) : ℕ :=
  let q := packing S C
  let grounded := ∃ u ∈ C, ∃ i, (S.Λ i).grounded ∧ ((S.Λ i).sign u).isSome
  q - if 0 < q ∧ ¬ grounded then 1 else 0

/-- Theorem 11.3(iii). Columns of the blocks attached to C by a nonzero terminal. -/
def componentColumns (S : TUBlocks n) (C : Finset (Fin S.v)) : Set (Fin n) :=
  {j | ∃ i, j ∈ S.part i ∧ ∃ u ∈ C, ((S.Λ i).sign u).isSome}

/-- Theorem 11.3(iii). A full interval of powers of two, globally and separately
on every component. Blocks with empty lists only contribute the factor one. -/
def MinorSet (S S' : TUBlocks n) : Prop :=
  spectrum (S.space false) = {d | ∃ j ≤ ∑ C ∈ components S', exponent S' C, d = 2 ^ j} ∧
  ∀ C ∈ components S', spectrum (proj (S'.space false) (componentColumns S' C)) =
    {d | ∃ j ≤ exponent S' C, d = 2 ^ j}

/-! ## Section 12. Tables on three terminals -/

/-- Lemma 12.2. Apply Paper II's definitions on nonempty tables. -/
def asTable (C : TraceTable G) (h : 0 < C.size) : Ports.Table G :=
  ⟨C.size, C.entry, h, C.valid, C.distinct⟩

/-- Lemma 12.2(ii). The trace box can be empty. -/
def traceBox (l u : Triple) : Set Triple := {ξ ∈ W | l ≤ ξ ∧ ξ ≤ u}

/-- Lemma 12.2(iii). An affine cost on integral traces. -/
def AffineCost (ψ : Triple → ℚ) : Prop :=
  ∃ (b : ℚ) (p : Fin 3 → ℚ), ∀ ξ, ψ ξ = b + ∑ i, p i * ξ i

/-- Lemma 12.2(iii). The lattice generated by differences of allowed traces. -/
def traceLattice (C : TraceTable G) : AddSubgroup Triple :=
  AddSubgroup.closure {z | ∃ ξ ∈ C.domain, ∃ η ∈ C.domain, z = ξ - η}

/-- Lemma 12.2(iii). The label shift is affine on the allowed traces. -/
def AffineLabel [AddCommGroup G] (C : TraceTable G) (φ : Triple → G) : Prop :=
  ∃ ξ₀ ∈ C.domain, ∃ (a₀ : G) (φ₀ : traceLattice C →+ G),
    ∀ ξ ∈ C.domain, ∃ h : ξ - ξ₀ ∈ traceLattice C, φ ξ = a₀ + φ₀ ⟨ξ - ξ₀, h⟩

/-- Lemma 12.2(iii). The finite entries after restricting traces to a coordinate box,
translating traces, or adding an affine function of the trace to costs or labels.
Restriction to a subgroup containing all labels is stated separately. -/
def TableChange [AddCommGroup G] (C : TraceTable G) (F : Triple → G → ℚ → Prop) : Prop :=
  (∃ l u, ∀ ξ a c, F ξ a c ↔ C.Offers ξ a c ∧ ξ ∈ traceBox l u) ∨
  (∃ z ∈ W, ∀ ξ a c, F ξ a c ↔ C.Offers (ξ - z) a c) ∨
  (∃ ψ, AffineCost ψ ∧ ∀ ξ a c, F ξ a c ↔ C.Offers ξ a (c - ψ ξ)) ∨
  (∃ φ, AffineLabel C φ ∧ ∀ ξ a c, F ξ a c ↔ C.Offers ξ (a - φ ξ) c)

open Interface (Operations)

/-- Lemma 12.2(iv) and Appendix A. Decode both input arrays by dividing each
numerator by its corresponding denominator. Retain the units supplied by `start`.
Only this fixed part of the program has access to the unreduced fractions. -/
def loadCutoff : Program :=
  let op := fun p ↦ Program.code (.rational (.prim p))
  let fst := op .fst
  let snd := op .snd
  -- A tabulation body receives the pair of arrays and the current index.
  let get := fun side ↦ ((fst.comp side).pair snd).comp (op .get)
  let decode := Program.tab (fst.comp (op .len)) (((get fst).pair (get snd)).comp (op .divQ))
  fst.pair (snd.comp ((fst.comp decode).pair (snd.comp decode)))

/-- Lemma 12.2(iv). Test every rational register, including those inside pairs
and vectors. Indices and bits are separate sorts of data in Appendix A. -/
def CutoffRegisters (ok : ℚ → Prop) : Value → Prop
  | .bit _ | .idx _ => True
  | .rat x => ok x
  | .pair x y => CutoffRegisters ok x ∧ CutoffRegisters ok y
  | .vec _ f => ∀ i, CutoffRegisters ok (f i)

/-- Lemma 12.2(iv). Only pair projections and vector lookups can copy the unit
supplied by `start`. Arithmetic must satisfy `ok` even when its result is 1. -/
def CutoffResult (ok : ℚ → Prop) : ICode → ℚ → Prop
  | .rational (.prim .fst) | .rational (.prim .snd) | .rational (.prim .get) =>
    fun q ↦ q = 1 ∨ ok q
  | _ => ok

/-- Lemma 12.2(iv). Check each primitive result, including discarded results and
both the quotient and remainder of integer division. The other rules only assemble
existing registers and indices. `OneCutoff` checks the decoded input separately. -/
inductive CutoffInvariant (ok : ℚ → Prop) : ∀ {p x a y}, Operations p x a y → Prop
  | code {p x a y} {h : Operations (.code p) x a y}
      (hy : CutoffRegisters (CutoffResult ok p) y) :
      CutoffInvariant ok h
  | pair {p q x a b y z} {h : Operations p x a y} {k : Operations q x b z}
      (hp : CutoffInvariant ok h) (hq : CutoffInvariant ok k) :
      CutoffInvariant ok (.pair h k)
  | comp {p q x a b y z} {h : Operations p x a y} {k : Operations q y b z}
      (hp : CutoffInvariant ok h) (hq : CutoffInvariant ok k) :
      CutoffInvariant ok (.comp h k)
  | branch {p q r x a b d y} {h : Operations p x a (.bit d)}
      {k : Operations (if d then q else r) x b y}
      (test : CutoffInvariant ok h) (run : CutoffInvariant ok k) :
      CutoffInvariant ok (.branch (q := q) (r := r) h k)
  | tab {p q x a n} {b : Fin n → ℕ} {y : Fin n → Value} {h : Operations p x a (.idx n)}
      {k : ∀ i : Fin n, Operations q (.pair x (.idx i.val)) (b i) (y i)}
      (count : CutoffInvariant ok h) (body : ∀ i, CutoffInvariant ok (k i)) :
      CutoffInvariant ok (.tab h k)
  | loop {p q r x n a b} {y : ℕ → Value} {c : Fin n → ℕ}
      {h : Operations p x a (.idx n)} {k : Operations q x b (y 0)}
      {l : ∀ i : Fin n, Operations r (.pair x (.pair (.idx i.val) (y i.val)))
        (c i) (y (i.val + 1))}
      (count : CutoffInvariant ok h) (init : CutoffInvariant ok k)
      (body : ∀ i, CutoffInvariant ok (l i)) :
      CutoffInvariant ok (.loop (y := y) h k l)
  | stop {p q x a} {h : Operations p x a (.bit false)} (test : CutoffInvariant ok h) :
      CutoffInvariant ok (.stop (q := q) h)
  | step {p q x y z a b c} {h : Operations p x a (.bit true)} {k : Operations q x b y}
      {l : Operations (.whileLoop p q) y c z} (test : CutoffInvariant ok h)
      (body : CutoffInvariant ok k) (rest : CutoffInvariant ok l) :
      CutoffInvariant ok (.step h k l)

/-- Lemma 12.2(iv). Decoding and search together take at most K(m² + 1) operations
and satisfy Appendix A's polynomial word and width bounds. The search may copy the
supplied unit and pays for forming 2 as 1 + 1. Every arithmetic result must be a
weight, T, 2 or an endpoint 2T / 2^j for 0 ≤ j ≤ m + 1. Each endpoint uses at most
`ratSize T + m + 1` bits. -/
def OneCutoff [AddCommGroup G] (C : TraceTable G) (program : Program) (K d e : ℕ) : Prop :=
  ∀ (ψ : Triple → ℚ), AffineCost ψ → ∀ (T : ℚ), 0 < T → ∀ m, C.size ≤ m →
    let w := fun i ↦ (C.entry i).c + ψ (C.entry i).q
    (∀ i, 0 ≤ w i) → ∀ (weights : IP.Fractions C.size) (scale : IP.Fractions 1),
    weights.val = w → scale.val 0 = T →
    let input : Value := .pair (.fractions weights) (.fractions scale)
    let decoded := start (.pair (.rats w) (.rats fun _ : Fin 1 ↦ T))
    let ok := fun x ↦ x ∈ Set.range w ∨
      ((x = T ∨ x = 2 ∨ ∃ j ≤ m + 1, x = 2 * T / 2 ^ j) ∧
        RationalTape.ratSize x ≤ RationalTape.ratSize T + m + 1)
    ∃ (t : ℚ) (loads ops : ℕ),
      Operations loadCutoff (start input) loads decoded ∧
      (∃ run : Operations program decoded ops (.rat t), CutoffInvariant ok run) ∧
      CutoffRegisters (fun q ↦ q = 1 ∨ ok q) decoded ∧ loads + ops ≤ K * (m ^ 2 + 1) ∧
      StrongRun (loadCutoff.comp program) d e m input (fun out ↦ out = .rat t) ∧
      (∃ j ≤ m, t = T / 2 ^ j) ∧
      ∃ D : TraceTable G, D.Exchange ∧
        (∀ ξ a c, D.Offers ξ a c ↔ C.Offers ξ a c ∧ c + ψ ξ ≤ t) ∧
        (∀ i, w i ≤ T / 2 ^ m → D.Offers (C.entry i).q (C.entry i).h (C.entry i).c) ∧
        ∀ ξ a c, D.Offers ξ a c → c + ψ ξ ≤ T

/-- Lemma 12.3(ii). Half the ℓ₁ distance to a given trace. -/
def penalty (ξ₀ ξ : Triple) : ℚ := (∑ j, |((ξ j : ℚ) - ξ₀ j)|) / 2

/-- Lemma 12.4. Native columns are signed pairs. Each table coordinate has
its own placement and sign, even at coincident vertices. -/
structure FlowTables (G : Type) (n m k : ℕ) where
  H : SignedGraph (Fin n) (Fin m)
  lower : Fin m → ℤ
  upper : Fin m → ℤ
  c : Fin m → ℚ
  γ : Fin m → G
  C : Fin k → TraceTable G
  place : Fin k → Fin 3 → Fin n
  sign : Fin k → Fin 3 → ℤˣ
  b : Fin n → ℤ

namespace FlowTables

variable {k : ℕ} (P : FlowTables G n m k)

/-- Lemma 12.4. Native values and the chosen entry of each table. -/
structure Choice where
  x : Fin m → ℤ
  entry : ∀ i, Fin (P.C i).size

/-- Lemma 12.4. The chosen trace, label and cost. -/
def chosen (Y : P.Choice) (i : Fin k) := (P.C i).entry (Y.entry i)

/-- Lemma 12.4. Ordinary feasibility enforces the intervals and balances. -/
def Feasible (Y : P.Choice) : Prop :=
  P.lower ≤ Y.x ∧ Y.x ≤ P.upper ∧
    P.H.incidence *ᵥ Y.x + ∑ i, ∑ j,
      (P.chosen Y i).q j • signedUnit (P.place i j) (P.sign i j) = P.b

/-- Lemma 12.4. Linear native cost plus entry costs. -/
def cost (Y : P.Choice) := IP.evaluate P.c Y.x + ∑ i, (P.chosen Y i).c

/-- Lemma 12.4. Total label, including the table labels. -/
def total [AddCommGroup G] (Y : P.Choice) := IP.evaluate P.γ Y.x + ∑ i, (P.chosen Y i).h

/-- Lemma 12.4. Positive placements and opposite native end signs. -/
def Ordinary : Prop :=
  (∀ i j, P.sign i j = 1) ∧ ∀ e, P.H.ε e = -P.H.ε' e

/-- Lemma 12.4. A list of exchange steps at table i starting at Y, with
all sublist guarantees of Definition 12.1. -/
structure Steps [AddCommGroup G] (Y : P.Choice) (i : Fin k) where
  count : ℕ
  z : Fin count → Triple
  ι : Fin count → G
  price : Fin count → ℚ
  endpoint : (P.C i).Offers ((P.chosen Y i).q + ∑ j, z j) ((P.chosen Y i).h + ∑ j, ι j)
    ((P.chosen Y i).c + ∑ j, price j)
  conformal : ∀ j, z j ∈ UnitTransferOrZero ∧
    ∀ l, 0 ≤ z j l * (∑ a, z a) l ∧ |z j l| ≤ |(∑ a, z a) l|
  sublist : ∀ J : Finset (Fin count), ∃ c,
    (P.C i).Offers ((P.chosen Y i).q + ∑ j ∈ J, z j) ((P.chosen Y i).h + ∑ j ∈ J, ι j) c ∧
    c ≤ (P.chosen Y i).c + ∑ j ∈ J, price j

/-- Lemma 12.4. A move is a single zero step or a cyclic sequence of pair
occurrences traversed in the double cover with distinct departure states. -/
def Move {A : Type} (ends : A → Option ((Fin n × ℤˣ) × (Fin n × ℤˣ))) (F : Set A) : Prop :=
  (∃ a, F = {a} ∧ ends a = none) ∨
  ∃ (l : ℕ) (_ : 0 < l) (e : Fin l ↪ A) (s : Fin l ↪ (Fin n × ℤˣ)),
    Set.range e = F ∧ ∀ i,
      let t := SignedGraph.mate (s (SignedGraph.next i))
      ends (e i) = some (s i, t) ∨ ends (e i) = some (t, s i)

/-- Lemma 12.4. The moves use all native unit changes and a sublist of
each table's steps. A selected step is used exactly once, and a transfer
eⱼ − eₗ contributes the two placed ends with signs εⱼ and −εₗ. -/
def WithinMoves [AddCommGroup G] (Y Z : P.Choice) (bound : ℕ) : Prop :=
  ∃ (D : ∀ i, P.Steps Y i) (J : ∀ i, Finset (Fin (D i).count)),
    (∀ i, (P.chosen Z i).q = (P.chosen Y i).q + ∑ j ∈ J i, (D i).z j ∧
      (P.chosen Z i).h = (P.chosen Y i).h + ∑ j ∈ J i, (D i).ι j ∧
      (P.chosen Z i).c = (P.chosen Y i).c + ∑ j ∈ J i, (D i).price j) ∧
    let δ := Z.x - Y.x
    let A := (Σ e, Fin (δ e).natAbs) ⊕ (Σ i, ↥(J i))
    ∃ (ends : A → Option ((Fin n × ℤˣ) × (Fin n × ℤˣ)))
      (l : ℕ) (move : A → Fin l), l ≤ bound ∧
      (∀ e j, let σ : ℤˣ := if δ e > 0 then 1 else -1
        ends (.inl ⟨e, j⟩) = some ((P.H.left e, σ * P.H.ε e), (P.H.right e, σ * P.H.ε' e))) ∧
      (∀ i j, let z := (D i).z j.val
        if z = 0 then ends (.inr ⟨i, j⟩) = none else
          ∃ a b, z a = 1 ∧ z b = -1 ∧ ends (.inr ⟨i, j⟩) =
            some ((P.place i a, P.sign i a), (P.place i b, -P.sign i b))) ∧
      ∀ t, Move ends {a | move a = t}

/-- Lemma 12.4. The distance bound applies separately to every native variable
and every table trace coordinate. -/
def Close (Y Z : P.Choice) (d : ℕ) : Prop :=
  (∀ e, (Z.x e - Y.x e).natAbs ≤ d) ∧
    ∀ i j, ((P.chosen Z i).q j - (P.chosen Y i).q j).natAbs ≤ d

end FlowTables

/-- Theorem 12.5. An integral directed network with three distinguished vertices. -/
structure Network where
  n : ℕ
  m : ℕ
  D : ArcEndpoints (Fin n) (Fin m)
  terminal : Fin 3 ↪ Fin n
  cost : Fin m → ℤ
  lower : Fin m → ℤ
  upper : Fin m → ℤ

namespace Network

variable (N : Network)

/-- Theorem 12.5. Draw the network in the closed unit disk with the terminals
at three successive boundary points. Arc interiors lie in the open disk and
avoid all vertices and all other arcs. -/
def OuterPlanarTerminals : Prop :=
  ∃ (p : Fin N.n ↪ (ℝ × ℝ)) (arc : Fin N.m → unitInterval → ℝ × ℝ),
    p (N.terminal 0) = (1, 0) ∧ p (N.terminal 1) = (0, 1) ∧ p (N.terminal 2) = (-1, 0) ∧
    (∀ u, (p u).1 ^ 2 + (p u).2 ^ 2 ≤ 1) ∧
    ∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      arc e 0 = p (N.D.tail e) ∧ arc e 1 = p (N.D.head e) ∧
      ∀ t, 0 < t → t < 1 →
        (arc e t).1 ^ 2 + (arc e t).2 ^ 2 < 1 ∧ arc e t ∉ Set.range p ∧
        ∀ a, a ≠ e → arc e t ∉ Set.range (arc a)

/-- Theorem 12.5. Graph, size and box requirements for both networks. -/
def Valid (ρ : ℕ) : Prop :=
  N.D.Connected ∧ N.D.Loopless ∧ N.OuterPlanarTerminals ∧
  N.n ≤ 18 * ρ ^ 2 + 6 * ρ + 4 ∧ N.m ≤ 27 * ρ ^ 2 + 6 * ρ + 3 ∧
  ∀ e, N.lower e ≤ N.upper e ∧ N.upper e ≤ N.lower e + 1

/-- Theorem 12.5. The arc order records endpoints, costs and bounds. -/
def output : Value :=
  .pair (.idx N.n) (.pair (.vec 3 fun i ↦ .idx (N.terminal i).val)
    (.pair (.vec N.m fun e ↦ .endpoints (N.D.tail e, N.D.head e))
      (.pair (.integerVector N.cost) (.pair (.integerVector N.lower) (.integerVector N.upper)))))

/-- Theorem 12.5. The empty minimum is +∞. -/
def Minimum (F : (Fin N.m → ℤ) → Prop) (c : WithTop ℤ) : Prop :=
  (∀ x, F x → c ≤ ↑(N.cost ⬝ᵥ x)) ∧ (c = ⊤ ∨ ∃ x, F x ∧ c = ↑(N.cost ⬝ᵥ x))

/-- Theorem 12.5(i),(iii). Deleted arcs are pinned to zero in place of their
original bounds. The negative of the outflow is the prescribed net inflow. -/
def Flow (deleted : Set (Fin N.m)) (ξ : Triple) (x : Fin N.m → ℤ) : Prop :=
  (∀ e, if e ∈ deleted then x e = 0 else N.lower e ≤ x e ∧ x e ≤ N.upper e) ∧
  -N.D.outflow x = GroupConstrainedIP.contribution N.terminal ξ

/-- Theorem 12.5(ii). An integral tension is a head-minus-tail difference.
Terminal potentials give the trace in the opposite cyclic difference convention. -/
def Tension (ξ : Triple) (x : Fin N.m → ℤ) : Prop :=
  N.lower ≤ x ∧ x ≤ N.upper ∧ ∃ η : Fin N.n → ℤ,
    (∀ e, x e = η (N.D.head e) - η (N.D.tail e)) ∧
    ∀ i, η (N.terminal i) - η (N.terminal (i + 1)) = ξ i

/-- Theorem 12.5(iii). Three fixed arcs form a triangle on the terminals,
with arbitrary orientations. All remaining bounds are [0,1]. -/
def Triangle (a : Fin 3 ↪ Fin N.m) : Prop :=
  (∀ i, N.lower (a i) = N.upper (a i) ∧
    ({N.D.tail (a i), N.D.head (a i)} : Set (Fin N.n)) =
      {N.terminal i, N.terminal (i + 1)}) ∧
  ∀ e ∉ Set.range a, N.lower e = 0 ∧ N.upper e = 1 ∧
    (N.D.tail e ∉ Set.range N.terminal ∨ N.D.head e ∉ Set.range N.terminal)

end Network

/-- Theorem 12.5. Enumerate the finite part of f in an arbitrary supplied order.
ρ is an integral register, so the operation bound only needs the number of entries. -/
def networkInput (ρ : ℕ) (Ω : Finset Triple) (order : Fin Ω.card ≃ ↥Ω)
    (f : Triple → WithTop ℤ) : Value :=
  .pair (.rat ρ) (.vec Ω.card fun i ↦
    .pair (.integerVector (order i).val) (.rat (((f (order i)).untopD 0 : ℤ) : ℚ)))

/-- Theorem 12.5. The first coordinate, then the second, is maximized.
Adding the constant to each minimum avoids subtraction at infinity. -/
def Represents (ρ : ℕ) (Ω : Finset Triple) (f : Triple → WithTop ℤ)
    (ξ₀ : Triple) (f₀ : ℤ) (N M : Network) : Prop :=
  ξ₀ ∈ Ω ∧ (∀ ξ ∈ Ω, ξ 0 < ξ₀ 0 ∨ (ξ 0 = ξ₀ 0 ∧ ξ 1 ≤ ξ₀ 1)) ∧
  f ξ₀ = ↑f₀ ∧ N.Valid ρ ∧ M.Valid ρ ∧
  (∀ ξ ∈ W, ∃ c, f ξ = c + ↑f₀ ∧
    N.Minimum (N.Flow ∅ ξ) c ∧ M.Minimum (M.Tension ξ) c) ∧
  ∃ a, N.Triangle a ∧ ∀ ζ ∈ W, ∃ c, f (ξ₀ + ζ) = c + ↑f₀ ∧
    N.Minimum (N.Flow (Set.range a) ζ) c

/-! ## Section 13. Signed graphs with few disjoint unbalanced cycles -/

/-- Section 13. The word labels, including zero, after deleting X. -/
def wordLabels [DecidableEq V] [AddCommGroup G] (H : SignedGraph V E) (γ : E → G)
    (X : Finset V) : Set G :=
  insert 0 {g | ∃ F : Finset E, H.Word F ∧
    (∀ e ∈ F, H.left e ∉ X ∧ H.right e ∉ X) ∧ ∑ e ∈ F, γ e = g}

/-- Section 13. The subgroup generated by cycle labels of the surviving double cover. -/
def coverGroup [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) (X : Finset V) :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle (cover H γ),
    (∀ u ∈ C.verts, u.1 ∉ X) ∧ C.gain = g}

/-- Theorem 13.4(i). The word labels realize the surviving subgroup. If an
original label was missing, every surviving cover cycle lies in a proper subgroup. -/
def WordEquality [DecidableEq V] [AddCommGroup G] (H : SignedGraph V E) (γ : E → G)
    (c : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ c ∧ wordLabels H γ X = ↑(coverGroup H γ X) ∧
    (wordLabels H γ ∅ ≠ Set.univ → ∃ K : AddSubgroup G, K ≠ ⊤ ∧
      ∀ C : SimpleCycle (cover H γ), (∀ u ∈ C.verts, u.1 ∉ X) → C.gain ∈ K)

/-- Lemma 13.5. The two intervals live on disjoint copies of the orders. -/
def twoIntervals {O₁ O₂ : Type} (A : I → Set O₁) (B : I → Set O₂) (i : I) :=
  Sum.inl '' A i ∪ Sum.inr '' B i

/-- Lemma 13.6. A track is a nonempty path ordered along its direction. -/
structure Track (H : SimpleGraph V) where
  length : ℕ
  p : Fin (length + 1) → V
  simple : Function.Injective p
  follows : ∀ i : Fin length, H.Adj (p i.castSucc) (p i.succ)

/-- Lemma 13.6. The induced graph on the selected tracks and all further
vertices, leaving the omitted vertices isolated. -/
def onTracks {H : SimpleGraph V} (P : I → Track H) (U : Set I) (x y : V) :=
  (∀ a, x ∈ Set.range (P a).p → a ∈ U) ∧
  (∀ a, y ∈ Set.range (P a).p → a ∈ U) ∧ H.Adj x y

/-- Lemma 13.6. Disjoint paths can equivalently be specified by disjoint
vertex sets each supporting a walk from the prefix to the suffix. -/
def TrackBound {H : SimpleGraph V} (P : I → Track H) (b : ℕ) : Prop :=
  ∀ U : Set I, ∀ a ∈ U, ∀ t : ℕ, ∀ {l : ℕ} (D : Fin l → Set V),
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i, ∃ x ∈ {x | ∃ j, (P a).p j = x ∧ j.val < t},
      ∃ y ∈ {y | ∃ j, (P a).p j = y ∧ t ≤ j.val},
        x ∈ D i ∧ y ∈ D i ∧ Relation.ReflTransGen
          (fun u v ↦ u ∈ D i ∧ v ∈ D i ∧ onTracks P U u v) x y) → l ≤ b

/-- Lemma 13.6. An injective numbering orders the vertices. Every prefix
has a vertex cover of its crossing edges of size at most d. -/
def CoveredOrder (H : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ ∀ i, ∃ X : Set V, X.ncard ≤ d ∧
    ∀ u ∈ {x | f x < i}, ∀ v ∉ {x | f x < i}, H.Adj u v → u ∈ X ∨ v ∈ X

/-- Proposition 13.7. Opposite end signs make each edge an ordinary arc. -/
def Directed (H : SignedGraph V E) : Prop := ∀ e, H.ε e = -H.ε' e

/-- Proposition 13.7(i). The three promises on words, unbalanced cycles
and the ℓ₁ norm of the total incidence vector. -/
def Bounded [DecidableEq V] [Fintype V] [Fintype E] (H : SignedGraph V E) (a q b : ℕ) : Prop :=
  Cutwidth.WordPackingAtMost H a ∧ H.PackingAtMost q ∧
    (∑ u, (Cutwidth.imbalance H u).natAbs) ≤ b

/-- Propositions 13.7–13.8. Encode both ends, with true for a negative sign. -/
def graphInput (H : SignedGraph (Fin n) (Fin m)) : Value :=
  .pair (.idx n) (.vec m fun e ↦ .pair (.endpoints (H.left e, H.right e))
    (.pair (.bit (decide (H.ε e = -1))) (.bit (decide (H.ε' e = -1)))))

/-- Proposition 13.7. Count parallel edges separately across a prefix. -/
def width (H : SignedGraph (Fin n) (Fin m)) (order : Equiv.Perm (Fin n)) : ℕ :=
  Cutwidth.width H (order.toEmbedding.trans Fin.valEmbedding)

/-- Proposition 13.7(i). The cutwidth ω′ is the minimum width over all vertex orders. -/
def cutwidth (H : SignedGraph (Fin n) (Fin m)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (width H)

/-- Proposition 13.7. After deleting vertices X and edges F, each surviving
edge has opposite switched signs. -/
def Switches (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (F : Finset (Fin m))
    (s : Fin n → ℤˣ) : Prop :=
  ∀ e ∉ F, H.left e ∉ X → H.right e ∉ X → (H.switch s).ε e = -(H.switch s).ε' e

/-- Proposition 13.7(i). Every directed cycle in the double cover is hit. -/
def AcyclicAfter (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (F : Finset (Fin m)) : Prop :=
  ∀ C : SimpleCycle (cover H fun _ ↦ ()), (∃ u ∈ C.verts, u.1 ∈ X) ∨ ∃ a ∈ C.arcs, a.1 ∈ F

/-- Proposition 13.7. A switching is specified by one negative-sign bit per vertex. -/
def switchOutput (s : Fin n → ℤˣ) : Value :=
  .vec n fun i ↦ .bit (decide (s i = -1))

/-- Proposition 13.7(i). The optimal width ω′ bounds the sizes of X and its incident edge set F.
One switching, equal to 1 on X, makes the remaining graph directed after either deletion. -/
def CutwidthOutput (H : SignedGraph (Fin n) (Fin m)) (a q ω : ℕ) (out : Value) : Prop :=
  ∃ (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (F : Finset (Fin m)) (s : Fin n → ℤˣ),
    out = .pair (.vec n fun u ↦ .idx (order u).val)
      (.pair (.pair (.mask X) (switchOutput s)) (.pair (.mask F) (switchOutput s))) ∧
    width H order ≤ ω ∧ (∀ f, width H order ≤ width H f) ∧
    X.card ≤ (1 + 2 * cutwidth H) * (a + q) ∧ AcyclicAfter H X ∅ ∧ Switches H X ∅ s ∧
    F = Finset.univ.filter (fun e ↦ H.left e ∈ X ∨ H.right e ∈ X) ∧
    F.card ≤ 2 * cutwidth H * (1 + 2 * cutwidth H) * (a + q) ∧
    AcyclicAfter H ∅ F ∧ Switches H ∅ F s ∧ (∀ v ∈ X, s v = 1)

/-- Proposition 13.7(ii). Some set of at most k edges meets every unbalanced cycle. -/
def CanBalance (H : SignedGraph (Fin n) (Fin m)) (k : ℕ) : Prop :=
  ∃ F : Finset (Fin m), F.card ≤ k ∧
    ∀ C : H.Cycle, C.Unbalanced → ∃ i, C.edge i ∈ F

/-- Proposition 13.7(ii). The polynomial algorithm returns a deletion and a switching. -/
def BalanceOutput (H : SignedGraph (Fin n) (Fin m)) (k : ℕ) (out : Value) : Prop :=
  ∃ F s, out = .pair (.mask F) (switchOutput s) ∧ F.card ≤ 8 * k + 64 * k ^ 2 ∧
    Switches H ∅ F s

/-- Proposition 13.8. A positively weighted cut with a distinguished crossing edge. -/
structure Cut (n m : ℕ) where
  X : Finset (Fin n)
  edge : Fin m
  α : ℚ

/-- Proposition 13.8. Both shores must contain an unbalanced cycle. -/
def Cut.Valid (H : SignedGraph (Fin n) (Fin m)) (D : Cut n m) :=
  0 < D.α ∧ crosses H D.X D.edge ∧
  (∃ C : H.Cycle, C.Unbalanced ∧ ∀ i, C.vertex i ∈ D.X) ∧
  (∃ C : H.Cycle, C.Unbalanced ∧ ∀ i, C.vertex i ∉ D.X)

/-- Proposition 13.8. Negate columns and costs at the support of y.
The equality is imposed separately at every edge. -/
def Certificate (H : SignedGraph (Fin n) (Fin m)) (c y : Fin m → ℤ)
    (φ : Fin n → ℚ) (ρ : Fin m → ℚ) (cuts : List (Cut n m)) : Prop :=
  (∀ e, 0 ≤ ρ e) ∧ (∀ D ∈ cuts, D.Valid H) ∧ ∀ e,
    let s : ℚ := if y e = 1 then -1 else 1
    s * c e = (∑ u, s * H.incidence u e * φ u) + ρ e +
      (cuts.map fun D ↦ D.α * ((if crosses H D.X e then 1 else 0) -
        if D.edge = e then 2 else 0)).sum

/-- Proposition 13.8. A false bit means infeasibility. Otherwise the reply
includes an optimum and the entire list of cuts, charged in the running time. -/
def FlowOutput (H : SignedGraph (Fin n) (Fin m)) (b : Fin n → ℤ) (c : Fin m → ℤ)
    (out : Value) : Prop :=
  (out = .bit false ∧ ∀ y, ¬ BinaryFlow H b y) ∨
  ∃ y φ ρ cuts, BinaryFlow H b y ∧ (∀ z, BinaryFlow H b z → c ⬝ᵥ y ≤ c ⬝ᵥ z) ∧
    Certificate H c y φ ρ cuts ∧
    out = .pair (.integerVector y) (.pair (.rats φ) (.pair (.rats ρ)
      (.ofList (fun D ↦ .pair (.mask D.X) (.pair (.idx D.edge.val) (.rat D.α))) cuts)))

/-- Proposition 13.9 and Lemma 13.10. The group is specified only by its
addition table. Each arc carries its endpoints, label index and rational weight. -/
def directedInput [AddCommGroup G] {l : ℕ} (number : Fin l ≃ G)
    (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : IP.Fractions m) : Value :=
  .pair (.idx n) (.pair (.fixedTable number) (.pair (.fractions w)
    (.vec m fun e ↦ .pair (.endpoints (Γ.tail e, Γ.head e)) (.groupIndex number (Γ.gain e)))))

/-- Proposition 13.9(ii). The list retains repeated cycles as separate occurrences. -/
def LightList [AddCommGroup G] (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (a₀ : ℚ) (P₀ : ℕ) (L : List (SimpleCycle Γ)) : Prop :=
  0 < n ∧ L.length = P₀ * n ∧ (∀ C ∈ L, C.gain ≠ 0 ∧ (C.arcs.map w).sum < a₀) ∧
  ∀ u, L.countP (fun C ↦ decide (u ∈ C.verts)) ≤ 3 * n

/-- Proposition 13.9. The reply gives lengths or an explicit cycle list.
The certificate implication is stated separately for every such list. -/
def TollOutput [AddCommGroup G] (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (a₀ : ℚ) (P₀ : ℕ) (out : Value) : Prop :=
  (∃ y, out = .pair (.bit true) (.rats y) ∧ VertexLengths.Charges Γ w a₀ P₀ y) ∨
  (∃ L : List (SimpleCycle Γ), LightList Γ w a₀ P₀ L ∧
    out = .pair (.bit false) (.ofList (fun C ↦ .ofList (fun e ↦ .idx e.val) C.arcs) L))

end SignedCycles
open SignedCycles

/-! ## Statements -/

namespace terminalDifferencesInConnectedBlocks_aux_basis

open Finset

variable {I E V J : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {T : Matrix I E ℤ} {basis : I ↪ E} {P : Matrix V E ℚ}

/-- Unit nonbasic coordinate and the unique basic correction. -/
def fund (T : Matrix I E ℤ) (b : I ↪ E) (e : E) : E → ℤ :=
  fun j ↦ (if j = e then 1 else 0) - ∑ i, if j = b i then T i e else 0

def rat (z : E → ℤ) : E → ℚ := fun j ↦ z j

omit [Fintype I] [Fintype E] in
lemma basic (hId : T.submatrix id basis = 1) (i k : I) :
    T i (basis k) = if i = k then 1 else 0 := by
  simpa [Matrix.one_apply] using congrArg (fun M ↦ M i k) hId

omit [DecidableEq I] [Fintype E] in
lemma off {j : E} (hj : j ∉ Set.range basis) (e : E) :
    fund T basis e j = if j = e then 1 else 0 := by
  have h (i) : j ≠ basis i := fun eq ↦ hj ⟨i,eq.symm⟩
  simp [fund,h]

omit [Fintype E] in
lemma on_basis {e : E} (he : e ∉ Set.range basis) (i) :
    fund T basis e (basis i) = -T i e := by
  have h : basis i ≠ e := fun eq ↦ he ⟨i,eq⟩
  simp [fund,h,basis.injective.eq_iff]

omit [DecidableEq I] in
lemma read (P : Matrix V E ℚ) (e : E) (v : V) :
    (P *ᵥ rat (fund T basis e)) v = P v e - ∑ i, P v (basis i) * T i e := by
  simp only [Matrix.mulVec,dotProduct,rat,fund,Int.cast_sub,Int.cast_ite,Int.cast_one,
    Int.cast_zero,Int.cast_sum,mul_sub,mul_ite,mul_one,mul_zero,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset I))]
  simp

lemma inside (hId : T.submatrix id basis = 1) (e : E) :
    rat (fund T basis e) ∈ kernel T := by
  change overQ T *ᵥ rat (fund T basis e) = 0
  funext i
  rw [read]
  simp [overQ,basic hId,ite_mul]

lemma zero_on_free (hId : T.submatrix id basis = 1) {y : E → ℚ}
    (hy : y ∈ kernel T) (h : ∀ j ∉ Set.range basis, y j = 0) : y = 0 := by
  change overQ T *ᵥ y = 0 at hy
  funext j
  by_cases hj : j ∈ Set.range basis
  · obtain ⟨i,rfl⟩ := hj
    have sub : univ.image basis ⊆ univ := subset_univ _
    have eq : (∑ k ∈ univ.image basis, overQ T i k * y k) = 0 :=
      (sum_subset sub fun k _ hk ↦ by rw [h k (by simpa using hk),mul_zero]).trans
        (congrFun hy i)
    rw [sum_image basis.injective.injOn] at eq
    simpa [overQ,basic hId,ite_mul] using eq
  exact h j hj

lemma line (hId : T.submatrix id basis = 1) {e : E} (he : e ∉ Set.range basis)
    {y : E → ℚ} (hy : y ∈ kernel T)
    (hsub : Function.support y ⊆ Function.support (fund T basis e)) :
    y = y e • rat (fund T basis e) := by
  apply sub_eq_zero.mp
  refine zero_on_free hId ((kernel T).sub_mem hy ((kernel T).smul_mem _ (inside hId e))) ?_
  intro j hj
  by_cases h : j = e
  · subst j
    simp [rat,off he]
  · have zero : y j = 0 := by
      by_contra ne
      exact hsub ne (by simp [off hj,h])
    simp [rat,off hj,h,zero]

omit [Fintype E] in
lemma support {z : E → ℤ} {y : E → ℚ} {c : ℚ} (hc : c ≠ 0)
    (h : y = c • rat z) : Function.support y = Function.support z := by
  ext i
  simp [Function.mem_support,h,rat,hc]

lemma fund_circuit (hId : T.submatrix id basis = 1) {e : E}
    (he : e ∉ Set.range basis) : Circuit (kernel T) (fund T basis e) := by
  have one : fund T basis e e = 1 := by simp [off he]
  refine ⟨fun h ↦ by simp [h] at one,inside hId e,?_,?_⟩
  · apply Nat.eq_one_of_dvd_one
    simpa [one] using gcd_dvd (s := univ) (f := fun j ↦ (fund T basis e j).natAbs) (mem_univ e)
  intro y ne hy sub
  have eq := line hId he hy sub
  exact support (fun h ↦ ne (by simpa [h] using eq)) eq

omit [Fintype I] [DecidableEq I] in
lemma reverse {u v : V → ℚ} (h : Occurs T P u v) : Occurs T P v u := by
  obtain ⟨z,⟨nz,hz,hg,min⟩,eq⟩ := h
  have neg : rat (-z) = - rat z := by ext; simp [rat]
  refine ⟨-z, ⟨neg_ne_zero.mpr nz,?_,by simpa using hg,?_⟩,?_⟩
  · change rat (-z) ∈ kernel T
    rw [neg]
    exact (kernel T).neg_mem hz
  · simpa using min
  · change P *ᵥ rat (-z) = _
    change P *ᵥ rat z = _ at eq
    rw [neg,Matrix.mulVec_neg,eq,neg_sub]

variable [Fintype J] {a : J → V → ℚ}

def Images (T : Matrix I E ℤ) (P : Matrix V E ℚ) (a : J → V → ℚ) :=
  ∀ z, Circuit (kernel T) z → P *ᵥ rat z = 0 ∨ ∃ i j, P *ᵥ rat z = a i - a j

omit [Fintype J] in
lemma columns (hId : T.submatrix id basis = 1) (hP : P.submatrix id basis = 0)
    (h : Images T P a) (e : E) (ne : P.col e ≠ 0) :
    ∃ i j, a i ∈ used T P (Set.range a) ∧ a j ∈ used T P (Set.range a) ∧
      P.col e = a i - a j := by
  have zero (v i) : P v (basis i) = 0 := congrArg (fun M ↦ M v i) hP
  have free : e ∉ Set.range basis := by
    rintro ⟨i,rfl⟩
    exact ne (funext fun v ↦ zero v i)
  have hc := fund_circuit hId free
  have eq : P *ᵥ rat (fund T basis e) = P.col e := by
    funext v
    rw [read]
    simp [zero]
  obtain ⟨i,j,he⟩ := (h _ hc).resolve_left (eq ▸ ne)
  have diff := eq.symm.trans he
  have neq : a i ≠ a j := fun h ↦ ne (by rw [diff,h,sub_self])
  have occ : Occurs T P (a i) (a j) := ⟨_,hc,he⟩
  exact ⟨i,j,⟨⟨i,rfl⟩,_,⟨j,rfl⟩,neq,Or.inl occ⟩,
    ⟨⟨j,rfl⟩,_,⟨i,rfl⟩,neq.symm,Or.inr occ⟩,diff⟩

variable {d : ℕ}

private lemma initial_sum (u : Fin (d+1) → V → ℚ) (i : Fin (d+1)) :
    ∃ z : Fin d → ℤ, differences u *ᵥ rat z = u 0 - u i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact ⟨0, by rw [show rat (0 : Fin d → ℤ) = 0 by ext; simp [rat], mulVec_zero]; exact (sub_self _).symm⟩
  | succ i ih =>
    let j : Fin d := ⟨i,by omega⟩
    obtain ⟨z,h⟩ := ih (by omega)
    change differences u *ᵥ rat z = u 0 - u j.castSucc at h
    have add : rat (z + Pi.single j 1) = rat z + Pi.single j 1 := by
      ext
      simp [rat,Pi.single_apply]
    refine ⟨z + Pi.single j 1,?_⟩
    rw [add,Matrix.mulVec_add,h,Matrix.mulVec_single_one]
    change u 0 - u j.castSucc + (u j.castSucc - u j.succ) = u 0 - u j.succ
    abel

omit [Fintype E] in
lemma factor (u : Fin (d+1) → V → ℚ)
    (h : ∀ e, P.col e ≠ 0 → ∃ i j, P.col e = u i - u j) :
    ∃ A : Matrix (Fin d) E ℤ, P = differences u * overQ A := by
  have col (e) : ∃ z : Fin d → ℤ, P.col e = differences u *ᵥ rat z := by
    by_cases he : P.col e = 0
    · exact ⟨0, by rw [he,show rat (0 : Fin d → ℤ) = 0 by ext; simp [rat],mulVec_zero]⟩
    obtain ⟨i,j,hij⟩ := h e he
    obtain ⟨x,hx⟩ := initial_sum u i
    obtain ⟨y,hy⟩ := initial_sum u j
    refine ⟨y-x,?_⟩
    rw [show rat (y-x) = rat y - rat x by ext; simp [rat], Matrix.mulVec_sub,hy,hx,hij]
    abel
  choose z hz using col
  let A : Matrix (Fin d) E ℤ := Matrix.of fun i e ↦ z e i
  refine ⟨A,?_⟩
  ext v e
  exact congrFun (hz e) v

omit [Fintype I] [DecidableEq I] in
lemma unique (u : Fin (d+1) → V → ℚ) (hP : P.submatrix id basis = 0)
    (A : Matrix (Fin d) E ℤ) (he : P = differences u * overQ A) (hr : d ≤ P.rank) :
    ∃! A : Matrix (Fin d) E ℤ, P = differences u * overQ A ∧
      LinearIndependent ℚ (overQ A).row ∧ A.submatrix id basis = 0 := by
  have lo : d ≤ (differences u).rank :=
    hr.trans (by rw [he]; exact Matrix.rank_mul_le_left _ _)
  have li : LinearIndependent ℚ (differences u).col := by
    rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_fin,Set.finrank,
      ← rank_eq_finrank_span_cols]
    exact lo
  have inj := Matrix.mulVec_injective_iff.mpr li
  have read (B : Matrix (Fin d) E ℤ) (hb : P = differences u * overQ B) (e : E) :
      differences u *ᵥ (overQ B).col e = P.col e := by
    rw [hb]; rfl
  refine ⟨A,⟨he,?_,?_⟩,?_⟩
  · rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_fin,Set.finrank,
      ← rank_eq_finrank_span_row]
    exact hr.trans (by rw [he]; exact Matrix.rank_mul_le_right _ _)
  · ext i j
    have zero : P.col (basis j) = 0 := funext fun v ↦ congrArg (fun M ↦ M v j) hP
    have eq := inj ((read A he (basis j)).trans (zero.trans (mulVec_zero _).symm))
    exact Int.cast_eq_zero.mp (show (A i (basis j) : ℚ) = 0 from congrFun eq i)
  · rintro B ⟨hb,_,_⟩
    ext i e
    have eq := inj ((read B hb e).trans (read A he e).symm)
    exact Int.cast_injective (α := ℚ) (congrFun eq i)

end terminalDifferencesInConnectedBlocks_aux_basis
end GroupOptimization.DeltaModularIP
end
