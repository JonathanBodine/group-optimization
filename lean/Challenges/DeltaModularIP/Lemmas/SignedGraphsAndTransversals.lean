module

public import Challenges.DeltaModularIP.Systems
public import Challenges.DeltaModularIP.Optimization
public import Challenges.GroupConstrainedIP.Lemmas.TableData
public import Challenges.GroupConstrainedIP.Lemmas.LinkageData
public import Challenges.CongruencySubmodular.Families
public import Challenges.DeltaModularIP.Shared.Blocks
public import Challenges.DeltaModularIP.Shared.RootInequalities
public import Challenges.DeltaModularIP.Shared.PortWalks
public import Challenges.DeltaModularIP.Shared.PackingGains
public import Challenges.DeltaModularIP.Shared.Flows
public import Challenges.DeltaModularIP.Shared.DirectedWalls
public import Challenges.DeltaModularIP.Shared.Tests

/-!
# Signed graphs and transversals (Sections 11–14)

The definitions follow the four sections. The results begin with Lemma 11.1 below.
Definition 12.1 is `TraceTable.Exchange` in the shared signed graph definitions.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical

namespace SignedCycles

variable {V E I G : Type} {n m r v : ℕ}

/-! ## Section 11. TU blocks coupled through a signed graph

For a system `S`, `S.space true` is the kernel of the stacked matrix and
`S.space false` is its row space.
-/

/-- Lemma 11.1 (Terminal differences in connected blocks). The bipartite support graph joins a
basis column to each nonbasis column with a nonzero entry in its row. -/
def ConnectedBlock (T : Matrix I E ℤ) (basis : I ↪ E) : Prop :=
  (SimpleGraph.fromRel fun x y ↦ y ∉ Set.range basis ∧
    ∃ i, basis i = x ∧ T i y ≠ 0).Connected

/-- Lemma 11.1 (Terminal differences in connected blocks). An ordered difference occurs as a
circuit image. -/
def Occurs [Fintype E] (T : Matrix I E ℤ) (P : Matrix V E ℚ) (a b : V → ℚ) : Prop :=
  ∃ z, Circuit (kernel T) z ∧ P *ᵥ (fun j ↦ (z j : ℚ)) = a - b

/-- Lemma 11.1 (Terminal differences in connected blocks). Only nonzero circuit images use points
of the list. -/
def used [Fintype E] (T : Matrix I E ℤ) (P : Matrix V E ℚ) (L : Set (V → ℚ)) :=
  {a ∈ L | ∃ b ∈ L, a ≠ b ∧ (Occurs T P a b ∨ Occurs T P b a)}

/-- Lemma 11.2 (Graphic host reduction). Count the zero terminal as well when it is present. -/
def terminalCount (Λ : TerminalList v) := Λ.arity + if Λ.grounded then 1 else 0

/-- Lemma 11.2 (Graphic host reduction). A private row is assigned to its block, including rows of
zeros. -/
def PrivateRows (S : TUBlocks n) (owner : Fin S.m → Fin S.t) : Prop :=
  ∀ u j, j ∉ S.part (owner u) → S.M u j = 0

/-- Lemma 11.2(i) (Graphic host reduction). Old columns and vertices come first. Unchanged blocks
keep their private rows up to permutation, and their coupling rows extend by zero. -/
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

/-- Lemma 11.2(i) (Graphic host reduction). Each output block belongs to the old block it
replaces. Only blocks with more than three terminals may split. All output lists remain
ungrounded. The numbered lemma specifies terminal signs and global spaces. The proof in Appendix F
also gives different blocks disjoint sets of new vertices and preserves their individual exports.
Those stronger facts are used in the construction for Theorem 11.3 (Three terminals and the minor
set). -/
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

/-- Lemma 11.2(ii) (Graphic host reduction). Set the new columns to zero in the kernel, and
restrict the row space to the old columns before comparing the minor ratio. -/
def HostSpaces (S : TUBlocks n) (S' : TUBlocks (n + m)) : Prop :=
  (∀ x, x ∈ S.space true ↔ Fin.append x (0 : Fin m → ℚ) ∈ S'.space true) ∧
  let R := (S'.space false).map (read ℚ (Fin.castAdd m))
  S.space false = R ∧ μ (S.space false) = μ R

/-- Theorem 11.3(ii) (Three terminals and the minor set). An explicit integral TU row basis, with
coordinates of the block followed by the trace coordinates. -/
structure PairBasis (E : Type) (k : ℕ) where
  rows : ℕ
  matrix : Matrix (Fin rows) (E ⊕ Fin k) ℤ

/-- Theorem 11.3(ii) (Three terminals and the minor set). This basis spans exactly the allowed
coordinate-trace pairs. -/
def PairBasis.Describes {k : ℕ} (U : PairBasis E k) (allowed : (E → ℚ) → (Fin k → ℚ) → Prop) :=
  TU U.matrix ∧ LinearIndependent ℚ (overQ U.matrix).row ∧
  ∀ x t, Sum.elim x t ∈ row U.matrix ↔ allowed x t

/-- Theorem 11.3 (Three terminals and the minor set). Both bases accompany each block chart. The
row indices record which private rows of the output system belong to the block. -/
structure Description (S : TUBlocks n) (i : Fin S.t) where
  B : BlockChart S.v ↥(S.part i)
  index : Fin B.p → Fin S.m
  K : PairBasis ↥(S.part i) (B.r + 1)
  R : PairBasis ↥(S.part i) (if B.r = 2 then 3 else B.r)

/-- Theorem 11.3(i)–(ii) (Three terminals and the minor set). Check the two TU descriptions
locally, before imposing the coupling conditions. -/
def Description.Valid {S : TUBlocks n} {i : Fin S.t} (D : Description S i) : Prop :=
  D.B.Valid (S.Λ i) (S.coupling i) ∧
  (∀ u j, S.M (D.index u) j = if h : j ∈ S.part i then D.B.T u ⟨j, h⟩ else 0) ∧
  D.K.Describes (fun x ξ ↦ x ∈ kernel D.B.T ∧ ξ = D.B.kernelTrace x) ∧
  D.R.Describes (fun x t ↦ ∃ θ, D.B.RowAt x θ ∧ t = D.B.rowTrace θ)

/-- Theorem 11.3(ii) (Three terminals and the minor set). Combine the local descriptions. The
transpose of Q reads successive differences of signed terminal potentials, with zero at the
ground. -/
def Charts (S : TUBlocks n) (D : ∀ i, Description S i) : Prop :=
  Function.Bijective (fun u : Σ i, Fin (D i).B.p ↦ (D u.1).index u.2) ∧
  (∀ i, (D i).Valid) ∧
  ∀ x : Fin n → ℚ, let y := fun i (j : ↥(S.part i)) ↦ x j
    (x ∈ S.space true ↔ (∀ i, y i ∈ kernel (D i).B.T) ∧
      (∑ i, (D i).B.contribution (y i)) = 0) ∧
    (x ∈ S.space false ↔ ∃ φ : Fin S.v → ℚ, ∀ i,
      (D i).B.RowAt (y i) ((overQ (differences (D i).B.a))ᵀ *ᵥ φ))

/-- Theorem 11.3 (Three terminals and the minor set). Print each block row in increasing column
order. -/
def blockVector {F : Finset (Fin n)} (x : ↥F → ℤ) : Value :=
  .integerVector fun j : Fin F.card ↦ x (F.orderIsoOfFin rfl j)

/-- Theorem 11.3(ii) (Three terminals and the minor set). Print the TU basis with the trace last.
-/
def PairBasis.output {k : ℕ} {F : Finset (Fin n)} (U : PairBasis ↥F k) : Value :=
  .vec U.rows fun u ↦ .pair (blockVector fun j ↦ U.matrix u (.inl j))
    (.integerVector fun j ↦ U.matrix u (.inr j))

/-- Theorem 11.3 (Three terminals and the minor set). Output the row and basis column indices,
ordered terminals, A and both bases. Read the private T at the given row indices. In `(D.B.basis
u).val.val` the first projection forgets block membership and the second gives the original column
index. The terminal vector starts at a₀, which may be nonzero. At rank zero its sole entry is a
zero vector padding the empty list, just as the kernel trace is padded by zero. At rank two the
row trace has three coordinates (θ₁, θ₂, −θ₁−θ₂). -/
def Description.output {S : TUBlocks n} {i : Fin S.t} (D : Description S i) : Value :=
  .pair (.vec D.B.p fun u ↦ .pair (.idx (D.index u).val) (.idx (D.B.basis u).val.val))
    (.pair (.vec (D.B.r + 1) fun j ↦ .integerVector (D.B.a j))
      (.pair (.vec D.B.r fun u ↦ blockVector (D.B.A u)) (.pair D.K.output D.R.output)))

/-- Theorem 11.3 (Three terminals and the minor set). The input contains the two matrices and the
column masks alone. -/
def chartInput (S : TUBlocks n) (P : Matrix (Fin S.v) (Fin n) ℤ) : Value :=
  .pair (.idx n) (.pair (.integerMatrix S.M) (.pair (.integerMatrix P)
    (.vec S.t fun i ↦ .mask (S.part i))))

/-- Theorem 11.3(iii) (Three terminals and the minor set). Vertex sets of components, including
isolated vertices. -/
def components (S : TUBlocks n) : Finset (Finset (Fin S.v)) :=
  let H := S.linkGraph
  let adj := fun u v ↦ ∃ e, H.Joins e u v
  Finset.univ.image fun u ↦ Finset.univ.filter (Relation.ReflTransGen adj u)

/-- Theorem 11.3(iii) (Three terminals and the minor set). q_C counts the maximum packing of
unbalanced cycles in C. -/
def packing (S : TUBlocks n) (C : Finset (Fin S.v)) : ℕ :=
  sSup {k | ∃ Z : Fin k → S.linkGraph.Cycle,
    (∀ j, (Z j).Unbalanced ∧ Set.range (Z j).vertex ⊆ ↑C) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (Z i).vertex) (Set.range (Z j).vertex)}

/-- Theorem 11.3(iii) (Three terminals and the minor set). Subtract η_C when C has an unbalanced
cycle and no ground. -/
def exponent (S : TUBlocks n) (C : Finset (Fin S.v)) : ℕ :=
  let q := packing S C
  let grounded := ∃ u ∈ C, ∃ i, (S.Λ i).grounded ∧ ((S.Λ i).sign u).isSome
  q - if 0 < q ∧ ¬ grounded then 1 else 0

/-- Theorem 11.3(iii) (Three terminals and the minor set). Columns of the blocks attached to C by
a nonzero terminal. -/
def componentColumns (S : TUBlocks n) (C : Finset (Fin S.v)) : Set (Fin n) :=
  {j | ∃ i, j ∈ S.part i ∧ ∃ u ∈ C, ((S.Λ i).sign u).isSome}

/-- Theorem 11.3(iii) (Three terminals and the minor set). A full interval of powers of two,
globally and separately on every component. Blocks with empty lists only contribute the factor
one. -/
def MinorSet (S S' : TUBlocks n) : Prop :=
  spectrum (S.space false) = {d | ∃ j ≤ ∑ C ∈ components S', exponent S' C, d = 2 ^ j} ∧
  ∀ C ∈ components S', spectrum (proj (S'.space false) (componentColumns S' C)) =
    {d | ∃ j ≤ exponent S' C, d = 2 ^ j}

/-! ## Section 12. Tables on three terminals -/

/-- Lemma 12.2 (Exchange property). Apply Paper II's definitions on nonempty tables. -/
def asTable (C : TraceTable G) (h : 0 < C.size) : Ports.Table G :=
  ⟨C.size, C.entry, h, C.valid, C.distinct⟩

/-- Lemma 12.2(ii) (Exchange property). The trace box can be empty. -/
def traceBox (l u : Triple) : Set Triple := {ξ ∈ W | l ≤ ξ ∧ ξ ≤ u}

/-- Lemma 12.2(iii) (Exchange property). An affine cost on integral traces. -/
def AffineCost (ψ : Triple → ℚ) : Prop :=
  ∃ (b : ℚ) (p : Fin 3 → ℚ), ∀ ξ, ψ ξ = b + ∑ i, p i * ξ i

/-- Lemma 12.2(iii) (Exchange property). The lattice generated by differences of allowed traces.
-/
def traceLattice (C : TraceTable G) : AddSubgroup Triple :=
  AddSubgroup.closure {z | ∃ ξ ∈ C.domain, ∃ η ∈ C.domain, z = ξ - η}

/-- Lemma 12.2(iii) (Exchange property). The label shift is affine on the allowed traces. -/
def AffineLabel [AddCommGroup G] (C : TraceTable G) (φ : Triple → G) : Prop :=
  ∃ ξ₀ ∈ C.domain, ∃ (a₀ : G) (φ₀ : traceLattice C →+ G),
    ∀ ξ ∈ C.domain, ∃ h : ξ - ξ₀ ∈ traceLattice C, φ ξ = a₀ + φ₀ ⟨ξ - ξ₀, h⟩

/-- Lemma 12.2(iii) (Exchange property). The finite entries after restricting traces to a
coordinate box, translating traces, or adding an affine function of the trace to costs or labels.
Restriction to a subgroup containing all labels is stated separately. -/
def TableChange [AddCommGroup G] (C : TraceTable G) (F : Triple → G → ℚ → Prop) : Prop :=
  (∃ l u, ∀ ξ a c, F ξ a c ↔ C.Offers ξ a c ∧ ξ ∈ traceBox l u) ∨
  (∃ z ∈ W, ∀ ξ a c, F ξ a c ↔ C.Offers (ξ - z) a c) ∨
  (∃ ψ, AffineCost ψ ∧ ∀ ξ a c, F ξ a c ↔ C.Offers ξ a (c - ψ ξ)) ∨
  (∃ φ, AffineLabel C φ ∧ ∀ ξ a c, F ξ a c ↔ C.Offers ξ (a - φ ξ) c)

open Interface (Operations)

/-- Lemma 12.2(iv) (Exchange property) and Appendix A. Decode both input arrays by dividing each
numerator by its corresponding denominator. Retain the units supplied by `start`. Only this fixed
part of the program has access to the unreduced fractions. -/
def loadCutoff : Program :=
  let op := fun p ↦ Program.code (.rational (.prim p))
  let fst := op .fst
  let snd := op .snd
  -- A tabulation body receives the pair of arrays and the current index.
  let get := fun side ↦ ((fst.comp side).pair snd).comp (op .get)
  let decode := Program.tab (fst.comp (op .len)) (((get fst).pair (get snd)).comp (op .divQ))
  fst.pair (snd.comp ((fst.comp decode).pair (snd.comp decode)))

/-- Lemma 12.2(iv) (Exchange property). Test every rational register, including those inside pairs
and vectors. Indices and bits are separate sorts of data in Appendix A. -/
def CutoffRegisters (ok : ℚ → Prop) : Value → Prop
  | .bit _ | .idx _ => True
  | .rat x => ok x
  | .pair x y => CutoffRegisters ok x ∧ CutoffRegisters ok y
  | .vec _ f => ∀ i, CutoffRegisters ok (f i)

/-- Lemma 12.2(iv) (Exchange property). Only pair projections and vector lookups can copy the unit
supplied by `start`. Arithmetic must satisfy `ok` even when its result is 1. -/
def CutoffResult (ok : ℚ → Prop) : ICode → ℚ → Prop
  | .rational (.prim .fst) | .rational (.prim .snd) | .rational (.prim .get) =>
    fun q ↦ q = 1 ∨ ok q
  | _ => ok

/-- Lemma 12.2(iv) (Exchange property). Check each primitive result, including discarded results
and both the quotient and remainder of integer division. The other rules only assemble existing
registers and indices. `OneCutoff` checks the decoded input separately. -/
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

/-- Lemma 12.2(iv) (Exchange property). Decoding and search together take at most K(m² + 1)
operations and satisfy Appendix A's polynomial word and width bounds. The search may copy the
supplied unit and pays for forming 2 as 1 + 1. Every arithmetic result must be a weight, T, 2 or
an endpoint 2T / 2^j for 0 ≤ j ≤ m + 1. Each endpoint uses at most `ratSize T + m + 1` bits. -/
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

/-- Lemma 12.3(ii) (Composing unit transfers and an ℓ₁ penalty). Half the ℓ₁ distance to a given
trace. -/
def penalty (ξ₀ ξ : Triple) : ℚ := (∑ j, |((ξ j : ℚ) - ξ₀ j)|) / 2

/-- Lemma 12.4 (Proximity for signed flows with tables). Native columns are signed pairs. Each
table coordinate has its own placement and sign, even at coincident vertices. -/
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

/-- Lemma 12.4 (Proximity for signed flows with tables). Native values and the chosen entry of
each table. -/
structure Choice where
  x : Fin m → ℤ
  entry : ∀ i, Fin (P.C i).size

/-- Lemma 12.4 (Proximity for signed flows with tables). The chosen trace, label and cost. -/
def chosen (Y : P.Choice) (i : Fin k) := (P.C i).entry (Y.entry i)

/-- Lemma 12.4 (Proximity for signed flows with tables). Ordinary feasibility enforces the
intervals and balances. -/
def Feasible (Y : P.Choice) : Prop :=
  P.lower ≤ Y.x ∧ Y.x ≤ P.upper ∧
    P.H.incidence *ᵥ Y.x + ∑ i, ∑ j,
      (P.chosen Y i).q j • signedUnit (P.place i j) (P.sign i j) = P.b

/-- Lemma 12.4 (Proximity for signed flows with tables). Linear native cost plus entry costs. -/
def cost (Y : P.Choice) := IP.evaluate P.c Y.x + ∑ i, (P.chosen Y i).c

/-- Lemma 12.4 (Proximity for signed flows with tables). Total label, including the table labels.
-/
def total [AddCommGroup G] (Y : P.Choice) := IP.evaluate P.γ Y.x + ∑ i, (P.chosen Y i).h

/-- Lemma 12.4 (Proximity for signed flows with tables). Positive placements and opposite native
end signs. -/
def Ordinary : Prop :=
  (∀ i j, P.sign i j = 1) ∧ ∀ e, P.H.ε e = -P.H.ε' e

/-- Lemma 12.4 (Proximity for signed flows with tables). Record one witness of Definition 12.1
(Exchange property) (`TraceTable.Exchange`) at table i. `endpoint` adds the three step sums to the
entry chosen by Y. Thus the trace difference in `conformal` is the full sum of z, even when
`WithinMoves` selects only a sublist. -/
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

/-- Lemma 12.4 (Proximity for signed flows with tables). A move is a single zero-trace step or a
cyclic sequence of pair occurrences traversed in the double cover with distinct departure states.
-/
def Move {A : Type} (ends : A → Option ((Fin n × ℤˣ) × (Fin n × ℤˣ))) (F : Set A) : Prop :=
  (∃ a, F = {a} ∧ ends a = none) ∨
  ∃ (l : ℕ) (_ : 0 < l) (e : Fin l ↪ A) (s : Fin l ↪ (Fin n × ℤˣ)),
    Set.range e = F ∧ ∀ i,
      let t := SignedGraph.mate (s (SignedGraph.next i))
      ends (e i) = some (s i, t) ∨ ends (e i) = some (t, s i)

/-- Lemma 12.4 (Proximity for signed flows with tables). The moves use all native unit changes and
a sublist of each table's steps. A selected step is used exactly once, and a transfer eⱼ − eₗ
contributes the two placed ends with signs εⱼ and −εₗ. -/
def WithinMoves [AddCommGroup G] (Y Z : P.Choice) (bound : ℕ) : Prop :=
  ∃ (D : ∀ i, P.Steps Y i) (J : ∀ i, Finset (Fin (D i).count)),
    (∀ i, (P.chosen Z i).q = (P.chosen Y i).q + ∑ j ∈ J i, (D i).z j ∧
      (P.chosen Z i).h = (P.chosen Y i).h + ∑ j ∈ J i, (D i).ι j ∧
      (P.chosen Z i).c = (P.chosen Y i).c + ∑ j ∈ J i, (D i).price j) ∧
    let δ := Z.x - Y.x
    -- The left summand indexes individual copies of native unit changes. The right
    -- indexes selected table-step occurrences. `move` partitions them. A zero-trace
    -- step has no ends (`none`) and forms a move by itself.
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

/-- Lemma 12.4 (Proximity for signed flows with tables). The distance bound applies separately to
every native variable and every table trace coordinate. -/
def Close (Y Z : P.Choice) (d : ℕ) : Prop :=
  (∀ e, (Z.x e - Y.x e).natAbs ≤ d) ∧
    ∀ i j, ((P.chosen Z i).q j - (P.chosen Y i).q j).natAbs ≤ d

end FlowTables

/-- Theorem 12.5 (Planar three-terminal networks). An integral directed network with three
distinguished vertices. -/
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

/-- Theorem 12.5 (Planar three-terminal networks). Draw the network in the closed unit disk with
the terminals at three successive boundary points. Arc interiors lie in the open disk and avoid
all vertices and all other arcs. -/
def OuterPlanarTerminals : Prop :=
  ∃ (p : Fin N.n ↪ (ℝ × ℝ)) (arc : Fin N.m → unitInterval → ℝ × ℝ),
    p (N.terminal 0) = (1, 0) ∧ p (N.terminal 1) = (0, 1) ∧ p (N.terminal 2) = (-1, 0) ∧
    (∀ u, (p u).1 ^ 2 + (p u).2 ^ 2 ≤ 1) ∧
    ∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      arc e 0 = p (N.D.tail e) ∧ arc e 1 = p (N.D.head e) ∧
      ∀ t, 0 < t → t < 1 →
        (arc e t).1 ^ 2 + (arc e t).2 ^ 2 < 1 ∧ arc e t ∉ Set.range p ∧
        ∀ a, a ≠ e → arc e t ∉ Set.range (arc a)

/-- Theorem 12.5 (Planar three-terminal networks). Graph, size and box requirements for both
networks. -/
def Valid (ρ : ℕ) : Prop :=
  N.D.Connected ∧ N.D.Loopless ∧ N.OuterPlanarTerminals ∧
  N.n ≤ 18 * ρ ^ 2 + 6 * ρ + 4 ∧ N.m ≤ 27 * ρ ^ 2 + 6 * ρ + 3 ∧
  ∀ e, N.lower e ≤ N.upper e ∧ N.upper e ≤ N.lower e + 1

/-- Theorem 12.5 (Planar three-terminal networks). The arc order records endpoints, costs and
bounds. -/
def output : Value :=
  .pair (.idx N.n) (.pair (.vec 3 fun i ↦ .idx (N.terminal i).val)
    (.pair (.vec N.m fun e ↦ .endpoints (N.D.tail e, N.D.head e))
      (.pair (.integerVector N.cost) (.pair (.integerVector N.lower) (.integerVector N.upper)))))

/-- Theorem 12.5 (Planar three-terminal networks). The empty minimum is +∞. -/
def Minimum (F : (Fin N.m → ℤ) → Prop) (c : WithTop ℤ) : Prop :=
  (∀ x, F x → c ≤ ↑(N.cost ⬝ᵥ x)) ∧ (c = ⊤ ∨ ∃ x, F x ∧ c = ↑(N.cost ⬝ᵥ x))

/-- Theorem 12.5(i),(iii) (Planar three-terminal networks). Deleted arcs are pinned to zero in
place of their original bounds. The negative of the outflow is the prescribed net inflow. -/
def Flow (deleted : Set (Fin N.m)) (ξ : Triple) (x : Fin N.m → ℤ) : Prop :=
  (∀ e, if e ∈ deleted then x e = 0 else N.lower e ≤ x e ∧ x e ≤ N.upper e) ∧
  -N.D.outflow x = GroupConstrainedIP.contribution N.terminal ξ

/-- Theorem 12.5(ii) (Planar three-terminal networks). An integral tension is a head-minus-tail
difference. Terminal potentials give the trace in the opposite cyclic difference convention. -/
def Tension (ξ : Triple) (x : Fin N.m → ℤ) : Prop :=
  N.lower ≤ x ∧ x ≤ N.upper ∧ ∃ η : Fin N.n → ℤ,
    (∀ e, x e = η (N.D.head e) - η (N.D.tail e)) ∧
    ∀ i, η (N.terminal i) - η (N.terminal (i + 1)) = ξ i

/-- Theorem 12.5(iii) (Planar three-terminal networks). Three fixed arcs form a triangle on the
terminals, with arbitrary orientations. All remaining bounds are [0,1]. -/
def Triangle (a : Fin 3 ↪ Fin N.m) : Prop :=
  (∀ i, N.lower (a i) = N.upper (a i) ∧
    ({N.D.tail (a i), N.D.head (a i)} : Set (Fin N.n)) =
      {N.terminal i, N.terminal (i + 1)}) ∧
  ∀ e ∉ Set.range a, N.lower e = 0 ∧ N.upper e = 1 ∧
    (N.D.tail e ∉ Set.range N.terminal ∨ N.D.head e ∉ Set.range N.terminal)

end Network

/-- Theorem 12.5 (Planar three-terminal networks). Enumerate the finite part of f in an arbitrary
supplied order. ρ is an integral register, so the operation bound only needs the number of
entries. -/
def networkInput (ρ : ℕ) (Ω : Finset Triple) (order : Fin Ω.card ≃ ↥Ω)
    (f : Triple → WithTop ℤ) : Value :=
  -- Each order i belongs to Ω, so Theorem 12.5 gives f (order i) ≠ ⊤ and untopD never uses 0.
  .pair (.rat ρ) (.vec Ω.card fun i ↦
    .pair (.integerVector (order i).val) (.rat (((f (order i)).untopD 0 : ℤ) : ℚ)))

/-- Theorem 12.5 (Planar three-terminal networks). The first coordinate, then the second, is
maximized. Adding the constant to each minimum avoids subtraction at infinity. -/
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

/-- Theorem 13.4(i) (Labels of words after bounded deletion). The word labels realize the
surviving subgroup. If an original label was missing, every surviving cover cycle lies in a proper
subgroup. -/
def WordEquality [DecidableEq V] [AddCommGroup G] (H : SignedGraph V E) (γ : E → G)
    (c : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ c ∧ wordLabels H γ X = ↑(coverGroup H γ X) ∧
    (wordLabels H γ ∅ ≠ Set.univ → ∃ K : AddSubgroup G, K ≠ ⊤ ∧
      ∀ C : SimpleCycle (cover H γ), (∀ u ∈ C.verts, u.1 ∉ X) → C.gain ∈ K)

/-- Lemma 13.5 (Two-interval families). The two intervals live on disjoint copies of the orders.
-/
def twoIntervals {O₁ O₂ : Type} (A : I → Set O₁) (B : I → Set O₂) (i : I) :=
  Sum.inl '' A i ∪ Sum.inr '' B i

/-- Lemma 13.6 (Orders along tracks). A track is a nonempty path ordered along its direction. -/
structure Track (H : SimpleGraph V) where
  length : ℕ
  p : Fin (length + 1) → V
  simple : Function.Injective p
  follows : ∀ i : Fin length, H.Adj (p i.castSucc) (p i.succ)

/-- Lemma 13.6 (Orders along tracks). The induced graph on the selected tracks and all further
vertices, leaving the omitted vertices isolated. -/
def onTracks {H : SimpleGraph V} (P : I → Track H) (U : Set I) (x y : V) :=
  (∀ a, x ∈ Set.range (P a).p → a ∈ U) ∧
  (∀ a, y ∈ Set.range (P a).p → a ∈ U) ∧ H.Adj x y

/-- Lemma 13.6 (Orders along tracks). Disjoint paths can equivalently be specified by disjoint
vertex sets each supporting a walk from the prefix to the suffix. -/
def TrackBound {H : SimpleGraph V} (P : I → Track H) (b : ℕ) : Prop :=
  ∀ U : Set I, ∀ a ∈ U, ∀ t : ℕ, ∀ {l : ℕ} (D : Fin l → Set V),
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i, ∃ x ∈ {x | ∃ j, (P a).p j = x ∧ j.val < t},
      ∃ y ∈ {y | ∃ j, (P a).p j = y ∧ t ≤ j.val},
        x ∈ D i ∧ y ∈ D i ∧ Relation.ReflTransGen
          (fun u v ↦ u ∈ D i ∧ v ∈ D i ∧ onTracks P U u v) x y) → l ≤ b

/-- Lemma 13.6 (Orders along tracks). An injective numbering orders the vertices. Every prefix has
a vertex cover of its crossing edges of size at most d. -/
def CoveredOrder (H : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ ∀ i, ∃ X : Set V, X.ncard ≤ d ∧
    ∀ u ∈ {x | f x < i}, ∀ v ∉ {x | f x < i}, H.Adj u v → u ∈ X ∨ v ∈ X

/-- Proposition 13.7 (Cutwidth and balancing). Opposite end signs make each edge an ordinary arc.
-/
def Directed (H : SignedGraph V E) : Prop := ∀ e, H.ε e = -H.ε' e

/-- Proposition 13.7(i) (Cutwidth and balancing). The three promises on words, unbalanced cycles
and the ℓ₁ norm of the total incidence vector. -/
def Bounded [DecidableEq V] [Fintype V] [Fintype E] (H : SignedGraph V E) (a q b : ℕ) : Prop :=
  Cutwidth.WordPackingAtMost H a ∧ H.PackingAtMost q ∧
    (∑ u, (Cutwidth.imbalance H u).natAbs) ≤ b

/-- Proposition 13.7 (Cutwidth and balancing) and Proposition 13.8 (Binary signed flows with
cut certificates). Encode both ends, with true for a negative sign. -/
def graphInput (H : SignedGraph (Fin n) (Fin m)) : Value :=
  .pair (.idx n) (.vec m fun e ↦ .pair (.endpoints (H.left e, H.right e))
    (.pair (.bit (decide (H.ε e = -1))) (.bit (decide (H.ε' e = -1)))))

/-- Proposition 13.7 (Cutwidth and balancing). Read the permutation's values in Fin n as natural
ranks. Each nonempty prefix ends at a vertex v and consists of the ranks at most that of v. The
empty prefix has no crossing edges, so the same formula works for n = 0. -/
def width (H : SignedGraph (Fin n) (Fin m)) (order : Equiv.Perm (Fin n)) : ℕ :=
  Cutwidth.width H (order.toEmbedding.trans Fin.valEmbedding)

/-- Proposition 13.7(i) (Cutwidth and balancing). The cutwidth ω′ is the minimum width over all
vertex orders. -/
def cutwidth (H : SignedGraph (Fin n) (Fin m)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (width H)

/-- Proposition 13.7 (Cutwidth and balancing). After deleting vertices X and edges F, each
surviving edge has opposite switched signs. -/
def Switches (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (F : Finset (Fin m))
    (s : Fin n → ℤˣ) : Prop :=
  ∀ e ∉ F, H.left e ∉ X → H.right e ∉ X → (H.switch s).ε e = -(H.switch s).ε' e

/-- Proposition 13.7(i) (Cutwidth and balancing). Every directed cycle in the double cover is hit.
-/
def AcyclicAfter (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (F : Finset (Fin m)) : Prop :=
  ∀ C : SimpleCycle (cover H fun _ ↦ ()), (∃ u ∈ C.verts, u.1 ∈ X) ∨ ∃ a ∈ C.arcs, a.1 ∈ F

/-- Proposition 13.7 (Cutwidth and balancing). A switching is specified by one negative-sign bit
per vertex. -/
def switchOutput (s : Fin n → ℤˣ) : Value :=
  .vec n fun i ↦ .bit (decide (s i = -1))

/-- Proposition 13.7(i) (Cutwidth and balancing). The optimal width ω′ bounds the sizes of X and
its incident edge set F. One switching, equal to 1 on X, makes the remaining graph directed after
either deletion. -/
def CutwidthOutput (H : SignedGraph (Fin n) (Fin m)) (a q ω : ℕ) (out : Value) : Prop :=
  ∃ (order : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (F : Finset (Fin m)) (s : Fin n → ℤˣ),
    out = .pair (.vec n fun u ↦ .idx (order u).val)
      (.pair (.pair (.mask X) (switchOutput s)) (.pair (.mask F) (switchOutput s))) ∧
    width H order ≤ ω ∧ (∀ f, width H order ≤ width H f) ∧
    X.card ≤ (1 + 2 * cutwidth H) * (a + q) ∧ AcyclicAfter H X ∅ ∧ Switches H X ∅ s ∧
    F = Finset.univ.filter (fun e ↦ H.left e ∈ X ∨ H.right e ∈ X) ∧
    F.card ≤ 2 * cutwidth H * (1 + 2 * cutwidth H) * (a + q) ∧
    AcyclicAfter H ∅ F ∧ Switches H ∅ F s ∧ (∀ v ∈ X, s v = 1)

/-- Proposition 13.7(ii) (Cutwidth and balancing). Some set of at most k edges meets every
unbalanced cycle. -/
def CanBalance (H : SignedGraph (Fin n) (Fin m)) (k : ℕ) : Prop :=
  ∃ F : Finset (Fin m), F.card ≤ k ∧
    ∀ C : H.Cycle, C.Unbalanced → ∃ i, C.edge i ∈ F

/-- Proposition 13.7(ii) (Cutwidth and balancing). The polynomial algorithm returns a deletion and
a switching. -/
def BalanceOutput (H : SignedGraph (Fin n) (Fin m)) (k : ℕ) (out : Value) : Prop :=
  ∃ F s, out = .pair (.mask F) (switchOutput s) ∧ F.card ≤ 8 * k + 64 * k ^ 2 ∧
    Switches H ∅ F s

/-- Proposition 13.8 (Binary signed flows with cut certificates). A positively weighted cut with a
distinguished crossing edge. -/
structure Cut (n m : ℕ) where
  X : Finset (Fin n)
  edge : Fin m
  α : ℚ

/-- Proposition 13.8 (Binary signed flows with cut certificates). Both shores must contain an
unbalanced cycle. -/
def Cut.Valid (H : SignedGraph (Fin n) (Fin m)) (D : Cut n m) :=
  0 < D.α ∧ crosses H D.X D.edge ∧
  (∃ C : H.Cycle, C.Unbalanced ∧ ∀ i, C.vertex i ∈ D.X) ∧
  (∃ C : H.Cycle, C.Unbalanced ∧ ∀ i, C.vertex i ∉ D.X)

/-- Proposition 13.8 (Binary signed flows with cut certificates). Negate columns and costs at the
support of y. The equality is imposed separately at every edge. -/
def Certificate (H : SignedGraph (Fin n) (Fin m)) (c y : Fin m → ℤ)
    (φ : Fin n → ℚ) (ρ : Fin m → ℚ) (cuts : List (Cut n m)) : Prop :=
  (∀ e, 0 ≤ ρ e) ∧ (∀ D ∈ cuts, D.Valid H) ∧ ∀ e,
    let s : ℚ := if y e = 1 then -1 else 1
    s * c e = (∑ u, s * H.incidence u e * φ u) + ρ e +
      (cuts.map fun D ↦ D.α * ((if crosses H D.X e then 1 else 0) -
        if D.edge = e then 2 else 0)).sum

/-- Proposition 13.8 (Binary signed flows with cut certificates). A false bit means infeasibility.
Otherwise the reply includes an optimum and the entire list of cuts, charged in the running time.
-/
def FlowOutput (H : SignedGraph (Fin n) (Fin m)) (b : Fin n → ℤ) (c : Fin m → ℤ)
    (out : Value) : Prop :=
  (out = .bit false ∧ ∀ y, ¬ BinaryFlow H b y) ∨
  ∃ y φ ρ cuts, BinaryFlow H b y ∧ (∀ z, BinaryFlow H b z → c ⬝ᵥ y ≤ c ⬝ᵥ z) ∧
    Certificate H c y φ ρ cuts ∧
    out = .pair (.integerVector y) (.pair (.rats φ) (.pair (.rats ρ)
      (.ofList (fun D ↦ .pair (.mask D.X) (.pair (.idx D.edge.val) (.rat D.α))) cuts)))

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions) and Lemma 13.10
(Ordered partitions). The group is specified only by its addition table. Each arc carries its
endpoints, label index and rational weight. -/
def directedInput [AddCommGroup G] {l : ℕ} (number : Fin l ≃ G)
    (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : IP.Fractions m) : Value :=
  .pair (.idx n) (.pair (.fixedTable number) (.pair (.fractions w)
    (.vec m fun e ↦ .pair (.endpoints (Γ.tail e, Γ.head e)) (.groupIndex number (Γ.gain e)))))

/-- Proposition 13.9(ii) (Vertex lengths or a cheap subgraph that survives deletions). The list
retains repeated cycles as separate occurrences. The bound allows equality at 3n. Lemma M.5 gives
a strict bound for its own output. For n = 0, Appendix M returns zero vertex lengths, so only n >
0 admits this alternative. -/
def LightList [AddCommGroup G] (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (a₀ : ℚ) (P₀ : ℕ) (L : List (SimpleCycle Γ)) : Prop :=
  0 < n ∧ L.length = P₀ * n ∧ (∀ C ∈ L, C.gain ≠ 0 ∧ (C.arcs.map w).sum < a₀) ∧
  ∀ u, L.countP (fun C ↦ decide (u ∈ C.verts)) ≤ 3 * n

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions). The tag `true`
carries the vector of vertex lengths. The tag `false` carries a list of cycles, each encoded by
its ordered arc indices. The certificate implication is stated separately for every such list. -/
def TollOutput [AddCommGroup G] (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (a₀ : ℚ) (P₀ : ℕ) (out : Value) : Prop :=
  (∃ y, out = .pair (.bit true) (.rats y) ∧ VertexLengths.Charges Γ w a₀ P₀ y) ∨
  (∃ L : List (SimpleCycle Γ), LightList Γ w a₀ P₀ L ∧
    out = .pair (.bit false) (.ofList (fun C ↦ .ofList (fun e ↦ .idx e.val) C.arcs) L))

end SignedCycles

open SignedCycles

/-! ## Statements -/

/-- Lemma 11.1 (Terminal differences in connected blocks). Let T be connected and
integral with an identity column basis. The rational coupling P of rank r > 0
vanishes on that basis and maps each kernel circuit to zero or a difference of
points of an affinely independent list. Exactly r + 1 points occur in nonzero
images, and every ordered difference of distinct used points occurs. Successive
differences give a unique integral factor with independent rows, zero on the basis. -/
theorem terminalDifferencesInConnectedBlocks {I E V J : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [Fintype V] [Fintype J] (T : Matrix I E ℤ) (basis : I ↪ E)
    (P : Matrix V E ℚ) (a : J → V → ℚ) (r : ℕ)
    (hId : T.submatrix id basis = 1) (hP : P.submatrix id basis = 0)
    (ha : AffineIndependent ℚ a)
    (himages : ∀ z, Circuit (kernel T) z →
      let y := P *ᵥ (fun j ↦ (z j : ℚ))
      y = 0 ∨ ∃ i j, y = a i - a j)
    (hconnected : ConnectedBlock T basis) (hrank : P.rank = r) (hr : 0 < r) :
    ∃ u : Fin (r + 1) ↪ (V → ℚ), Set.range u = used T P (Set.range a) ∧
      (∀ i j, i ≠ j → Occurs T P (u i) (u j)) ∧
      ∃! A : Matrix (Fin r) E ℤ, P = differences u * overQ A ∧
        LinearIndependent ℚ (overQ A).row ∧ A.submatrix id basis = 0 := by
  sorry

/-- Lemma 11.2 (Graphic host reduction). Given ungrounded lists, keep blocks with at most
three terminals unchanged and replace the others by TU blocks with at most three terminals each.
All output lists are ungrounded. Terminals at old vertices come from the replaced block,
and those at new vertices have sign +1.
The construction takes polynomial bit time and preserves the kernel by zero extension and the row
space and its μ by restriction. -/
theorem graphicHostReduction :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n) (o : Fin S.m → Fin S.t),
      System S → PrivateRows S o → (∀ i, (S.Λ i).grounded = false) →
      BitRun program d e (n + S.m + S.v + S.t)
        (.pair S.input (.vec S.m fun u ↦ .idx (o u).val)) fun out ↦
        ∃ (m : ℕ) (S' : TUBlocks (n + m)) (o' : Fin S'.m → Fin S'.t),
          out = .pair S'.input (.vec S'.m fun u ↦ .idx (o' u).val) ∧
          Replaces S S' o o' ∧ HostSpaces S S' := by
  sorry

/-- Theorem 11.3 (Three terminals and the minor set). From the matrices and column partition
alone, construct in polynomial bit time a system on the same columns with the same kernel and row
space and explicit TU trace bases. Each block has an empty list or two or three terminals. In
basis order its private matrix is T = [I T′] and its coupling is QA, with Q the terminal
differences. A vanishes on the identity columns and stacking A below T gives independent rows. The
normalized nonzero absolute maximal minors are exactly the powers 2^j for 0 ≤ j ≤ ∑_C (q_C − η_C),
and for 0 ≤ j ≤ q_C − η_C on each component C. Here q_C is the maximum number of vertex-disjoint
unbalanced cycles in C, and η_C is one if q_C > 0 and C has no grounded vertex, zero otherwise.
The construction recovers lists, removes the ground and applies Lemma 11.2 (Graphic host
reduction) before assembling the charts. The packing numbers occur only in the mathematical
description of the output. The algorithm need not find a packing. -/
theorem threeTerminalsAndTheMinorSet :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n), System S →
      ∃ (S' : TUBlocks n) (D : ∀ i, Description S' i),
        let out := Value.pair S'.input (.vec S'.t fun i ↦ (D i).output)
        BitRun program d e (n + S.m + S.v + S.t) (chartInput S S.P) (· = out) ∧
        System S' ∧ S.v ≤ S'.v ∧ S'.space false = S.space false ∧ S'.space true = S.space true ∧
        Charts S' D ∧ MinorSet S S' := by
  sorry

/-- Lemma 12.2 (Exchange property). TU realizations imply exchange. Exchange
gives splitting, trace boxes and root inequalities. It survives box restriction,
translation of traces, affine changes to costs or labels, and restriction to a subgroup
containing all labels. Paper II's `Ports.Table` requires a nonempty table, so `asTable` converts
a `TraceTable` only when it has an entry. An empty table has exchange because there are no
pairs of entries.

For nonnegative weights C + ψ and at most m entries, part (iv) finds a threshold
t = T / 2^j with 0 ≤ j ≤ m. The entries of weight at most t retain exchange, include
every entry of weight at most T / 2^m and exclude every entry of weight above T.
Decoding and search together take O(m² + 1) operations with polynomial word and
register bounds. Besides T, weights and 2, the search forms only endpoints 2T / 2^j
for 0 ≤ j ≤ m + 1, of encoding length at most that of T plus m + 1. -/
theorem exchangeProperty :
    ∃ (program : Program) (K d e : ℕ), ∀ {G : Type} [AddCommGroup G] [Fintype G] (C : TraceTable G),
      (∀ h : 0 < C.size, GroupConstrainedIP.TURealizable (asTable C h) → C.Exchange) ∧
      (C.Exchange →
        (∀ h : 0 < C.size, (asTable C h).Splitting) ∧
        (∃ l u, (↑C.domain : Set Triple) = traceBox l u) ∧
        -- Only the two endpoint values need to be finite.
        RootInequalities C.cheapest ↑C.domain false ∧
        (∀ D : TraceTable G, TableChange C D.Offers → D.Exchange) ∧
        (∀ H : AddSubgroup G, (∀ i, (C.entry i).h ∈ H) → ∀ D : TraceTable H,
          (∀ ξ a c, D.Offers ξ a c ↔ C.Offers ξ a.val c) → D.Exchange) ∧
        OneCutoff C program K d e) := by
  sorry

/-- Lemma 12.3 (Composing unit transfers and an ℓ₁ penalty). Composable transfers
admit complementary entries preserving the sum of labels without increasing cost.
Adding half the ℓ₁ distance from any fixed zero-sum trace preserves exchange. -/
theorem composingUnitTransfersAndPenalty {G : Type} [AddCommGroup G] [Fintype G]
    (C : TraceTable G) (hC : C.Exchange) :
    (∀ ξ z w a₁ a₂ c₁ c₂, C.Offers (ξ + z) a₁ c₁ → C.Offers (ξ + w) a₂ c₂ →
      Transfer z → Transfer w → (z + w = 0 ∨ Transfer (z + w)) →
      ∃ a' a'' c' c'', C.Offers ξ a' c' ∧ C.Offers (ξ + z + w) a'' c'' ∧
        a' + a'' = a₁ + a₂ ∧ c' + c'' ≤ c₁ + c₂) ∧
    (∀ ξ₀ ∈ W, ∀ D : TraceTable G,
      (∀ ξ a c, D.Offers ξ a c ↔ C.Offers ξ a (c - penalty ξ₀ ξ)) → D.Exchange) ∧
    (∀ ζ ∈ W, penalty 0 ζ = ↑(Finset.univ.sup fun i ↦ (ζ i).natAbs)) := by
  sorry

/-- Lemma 12.4 (Proximity for signed flows with tables). Table entries may have rational
costs. From any optimum without the label constraint, every attainable target has an optimum
within g − 1 moves, each a simple double-cover cycle or a single step of zero trace.
The coordinate bounds are 2(g − 1) in general and g − 1 for ordinary flows. -/
theorem proximityForSignedFlowsWithTables {G : Type} [AddCommGroup G] [Fintype G]
    {n m k : ℕ} (P : FlowTables G n m k) (hH : Loopless P.H)
    (hC : ∀ i, (P.C i).Exchange)
    (Y : P.Choice) (hY : P.Feasible Y) (hmin : ∀ Z, P.Feasible Z → P.cost Y ≤ P.cost Z)
    (target : G) (hatt : ∃ Z, P.Feasible Z ∧ P.total Z = target) :
    let g := Fintype.card G
    ∃ Z, P.Feasible Z ∧ P.total Z = target ∧
      (∀ W, P.Feasible W → P.total W = target → P.cost Z ≤ P.cost W) ∧
      P.WithinMoves Y Z (g - 1) ∧ P.Close Y Z (2 * (g - 1)) ∧
      (P.Ordinary → P.Close Y Z (g - 1)) := by
  sorry

/-- Theorem 12.5 (Planar three-terminal networks). The integral costs are finite
exactly on a nonempty trace box Ω of widths at most 2ρ and satisfy the root
inequalities whenever all four values are finite. Construct the lexicographic
maximum, its cost and planar flow and tension networks realizing all shifted
costs. Removing the three fixed arcs gives the binary flow network for
displacements. Operations are polynomial in |Ω| and register lengths are
polynomial in the input encoding length. -/
theorem planarThreeTerminalNetworks :
    ∃ (program : Program) (d e : ℕ), ∀ (ρ : ℕ) (Ω : Finset Triple) (order : Fin Ω.card ≃ ↥Ω)
      (f : Triple → WithTop ℤ), 1 ≤ ρ → Ω.Nonempty →
      (∃ l u, (↑Ω : Set Triple) = traceBox l u ∧ ∀ i, u i - l i ≤ 2 * (ρ : ℤ)) →
      -- Here the root inequalities are required only when all four values are finite.
      (∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ Ω) → RootInequalities f ↑Ω true →
      StrongRun program d e Ω.card (networkInput ρ Ω order f) fun out ↦
        ∃ ξ₀ f₀ N M, Represents ρ Ω f ξ₀ f₀ N M ∧
          out = .pair (.pair (.integerVector ξ₀) (.rat f₀)) (.pair N.output M.output) := by
  sorry

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). The height-500 tower bound
forces a subdivided cylindrical wall of order r and r vertex-disjoint directed cycles. -/
theorem directedGridForIntersectingBrambles {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (Γ : GainMultidigraph V E Unit)
    (ℬ : Finset (Finset V)) (h : Bramble Γ ℬ (tow 500 (max 128 r))) :
    Nonempty (WallSubdivision Γ r) ∧
      ∃ C : Fin r → SimpleCycle Γ, Pairwise fun i j ↦ Disjoint (C i).verts (C j).verts := by
  sorry

/-- Lemma 13.2 (Rooted walls). For 1 ≤ s < r and bramble order at least
max(1,s−1) · tow₅₀₀(max(128,r)), one subdivision of the wall of order r works for all
deletions of fewer than s vertices. For each deletion, some ring of that subdivision lies
in the strong component selected by the bramble. The ring may depend on the deletion. -/
theorem rootedWalls {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (r s : ℕ) (hrs : s < r) (hs : 1 ≤ s) (Γ : GainMultidigraph V E Unit)
    (ℬ : Finset (Finset V)) (h : Bramble Γ ℬ (max 1 (s - 1) * tow 500 (max 128 r))) :
    ∃ D : WallSubdivision Γ r, ∀ X : Finset V, X.card < s →
      ∃ i, D.ring i ⊆ strongComponent Γ ℬ X := by
  sorry

/-- Theorem 13.3 (Cut theorem for signed graphs). Suppose at most q unbalanced cycles are
vertex-disjoint and some label is missing among binary selections using equally many ports
from each list, at most 2(g − 1) per list. Deleting a number of vertices bounded only by q and
the group order g puts the labels of all balanced collections of surviving port walks in one
proper subgroup. -/
theorem cutTheoremForSignedGraphs (q g : ℕ) (hg : 2 ≤ g) :
    ∃ c : ℕ, ∀ {V E I G : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
      [AddCommGroup G] [Fintype G] (H : SignedGraph V E) (γ : E → G) (P : PortLists V I G),
      Fintype.card G = g → Loopless H → H.PackingAtMost q → selections H γ P ≠ Set.univ →
      ∃ (X : Finset V) (K : AddSubgroup G), X.card ≤ c ∧ K ≠ ⊤ ∧
        BalancedCollections H γ P X K := by
  sorry

/-- Theorem 13.4 (Labels of words after bounded deletion). A common bound
depending only on q and g suffices for equality with the cycle-generated
subgroup, for signed words and for packings in directed multigraphs. If the original
word labels including zero miss a group element, all surviving double-cover cycles
have labels in one proper subgroup. -/
theorem labelsOfWordsAfterBoundedDeletion (q g : ℕ) (hg : 2 ≤ g) :
    ∃ cdel : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (H : SignedGraph V E) (γ : E → G), Loopless H → H.PackingAtMost q →
        WordEquality H γ cdel) ∧
      (∀ {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E G),
        PackingEquality Γ cdel) := by
  sorry

/-- Lemma 13.5 (Two-interval families). In two disjoint linear orders, a finite
family of unions of two nonempty intervals with packing number at most b
has a transversal of at most 8b points in total. The orders may be infinite. -/
theorem twoIntervalFamilies {I O₁ O₂ : Type} [Fintype I] [LinearOrder O₁] [LinearOrder O₂]
    (b : ℕ) (_hb : 1 ≤ b) (A : I → Set O₁) (B : I → Set O₂)
    (hA : ∀ i, (A i).Nonempty ∧ (A i).OrdConnected)
    (hB : ∀ i, (B i).Nonempty ∧ (B i).OrdConnected)
    (hpack : ∀ D : Finset I, (D : Set I).Pairwise
      (fun i j ↦ Disjoint (twoIntervals A B i) (twoIntervals A B j)) → D.card ≤ b) :
    ∃ (X : Finset O₁) (Y : Finset O₂), X.card + Y.card ≤ 8 * b ∧
      ∀ i, (↑X ∩ A i : Set O₁).Nonempty ∨ (↑Y ∩ B i : Set O₂).Nonempty := by
  sorry

/-- Lemma 13.6 (Orders along tracks). The directed tracks are disjoint with no edges
between them, and the remaining vertices are independent. In the graph induced by any
subfamily and the remaining vertices, at most b vertex-disjoint paths join any prefix
of a selected track to its suffix. There is a vertex order in which each prefix has
its own cover of the crossing edges by at most k(2b+1) vertices. -/
theorem ordersAlongTracks {V : Type} [Fintype V] (H : SimpleGraph V)
    (k b : ℕ) (P : Fin k → Track H)
    (_hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (P i).p) (Set.range (P j).p))
    (_hbetween : ∀ i j, i ≠ j → ∀ u v, ¬ H.Adj ((P i).p u) ((P j).p v))
    (hfurther : ∀ u v, ¬ onTracks P ∅ u v) (hpath : TrackBound P b) :
    CoveredOrder H (k * (2 * b + 1)) := by
  sorry

/-- Proposition 13.7 (Cutwidth and balancing). Directed incidence is TU. Given only
the loopless graph H with bounds a, q and b on word packing, unbalanced cycle packing and
total imbalance, the first algorithm finds an optimal order of width ω′ ≤ ω(a,q,b) in
(2 + |V| + |E|)^{O(ω′+1)} bit operations. It finds at most (1+2ω′)(a+q) vertices and their
at most 2ω′(1+2ω′)(a+q) incident edges. Either deletion leaves an acyclic directed double
cover, and one switching works for both deletions. The second algorithm, also given H alone,
balances it by deleting at most 8k+64k² edges whenever k suffice. Its bit bound is strongly
polynomial because the graph is encoded by indices and bits. -/
theorem cutwidthAndBalancing :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (H : SignedGraph V E),
      Loopless H → Directed H → TU H.incidence) ∧
    ∃ (ω cbal : ℕ × ℕ × ℕ → ℕ) (order balance : Program) (C d e : ℕ),
      Computable ω ∧ Computable cbal ∧
      (∀ a q b : ℕ, let w := ω (a, q, b)
        let k := 2 * w * (1 + 2 * w) * (a + q)
        cbal (a, q, b) = 8 * k + 64 * k ^ 2 ∧
        ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H → Bounded H a q b →
          BitRun order (C * (cutwidth H + 1)) (C * (cutwidth H + 1)) (n + m) (graphInput H)
            (CutwidthOutput H a q w) ∧ CanBalance H k) ∧
      ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (k : ℕ), Loopless H → CanBalance H k →
        BitRun balance d e (n + m) (graphInput H) (BalanceOutput H k) := by
  sorry

/-- Proposition 13.8 (Binary signed flows with cut certificates). In strongly
polynomial time report infeasibility or minimize integral cost at the prescribed
demands and give the rational potential, nonnegative slack and weighted cuts
with an unbalanced cycle on each shore. -/
theorem binarySignedFlowsWithCutCertificates :
    ∃ (program : Program) (d e : ℕ), ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m))
      (b : Fin n → ℤ) (c : Fin m → ℤ), Loopless H →
      StrongRun program d e (n + m)
        (.pair (graphInput H) (.pair (.integerVector b) (.integerVector c)))
        (FlowOutput H b c) := by
  sorry

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions).
In strongly polynomial time return nonnegative rational vertex lengths y summing to at most P₀,
so that with arc lengths w(uv)/a₀ + yᵥ every simple cycle of nonzero label has length at least one,
or list P₀n simple cycles of nonzero label, each of weight strictly below a₀. Each vertex lies on
at most 3n listed cycles, counting repetitions. Any such list certifies a subgraph of weight at
most F₀a₀ retaining a cycle of nonzero label after deletion of any set of at most cdl vertices. -/
theorem vertexLengthsOrCheapSubgraph (g cdl : ℕ) (hg : 2 ≤ g) (hcdl : 1 ≤ cdl) :
    let P₀ := VertexLengths.P g cdl 0
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G)
      (w : IP.Fractions m) (scale : IP.Fractions 1),
      l ≤ g → Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) → 0 < scale.val 0 →
      StrongRun program d e (n + m)
        (.pair (directedInput number Γ w) (.fractions scale))
        (TollOutput Γ w.val (scale.val 0) P₀) ∧
      -- Only the survival certificate uses Lemma M.7's real weights and bound F₀a₀.
      ∀ L, LightList Γ w.val (scale.val 0) P₀ L →
        VertexLengths.SurvivingSubgraph Γ (fun e ↦ (w.val e : ℝ)) (scale.val 0) g cdl := by
  sorry

/-- Lemma 13.10 (Ordered partitions). Construct a polynomial-size stage DAG in
strongly polynomial time. Each piece lies within distance 1/4 of its center in
both directions in the whole graph. For any list of at most cC simple paths or
cycles of total length at most cC, some order has at most 20000 cC² (12 + ⌈log₂ cC⌉)
arc occurrences crossing each prefix, counting both directions with multiplicity.
If every simple cycle of nonzero label has length at least one, supply piece potentials
realizing the labels of internal arcs shorter than 1/4. The trivial group covers unlabelled arcs. -/
theorem orderedPartitions (cC : ℕ) (hc : 1 ≤ cC) :
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : IP.Fractions m),
      Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) →
      StrongRun program d e (n + m + l) (directedInput number Γ w) fun out ↦
        ∃ D : Stages n G, out = D.output number ∧ D.Valid Γ w.val ∧ D.Orders Γ w.val cC := by
  sorry

/-- Theorem 14.1 (Transversals for polynomial tests). If every positive set
fails some test but the empty set passes them all, the primes and degrees alone
bound the minimum size of a transversal. -/
theorem transversalsForPolynomialTests {r : ℕ} (p d : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hdistinct : Function.Injective p) :
    ∃ b : ℕ, ∀ {E : Type} [Fintype E] [DecidableEq E] (L : Finset (Finset E))
      (𝔉 : Finset E → ℝ) (P : ∀ i, MvPolynomial E (ZMod (p i))),
      PositiveSets L 𝔉 → (∀ i, (P i).totalDegree ≤ d i ∧ test (P i) ∅ ≠ 0) →
      (∀ S ∈ L, 0 < 𝔉 S → ∃ i, test (P i) S = 0) → τ L 𝔉 ≤ b := by
  sorry

/-- Lemma 14.2 (One polynomial test). If a polynomial over a field is nonzero at the empty
set and vanishes on every positive set, its degree bounds the transversal number.
A polynomial over 𝔽ₚ of degree at most d that vanishes at the empty set and is nonzero
on every positive set gives the bound (p−1)d. -/
theorem onePolynomialTest {E : Type} [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (h : PositiveSets L 𝔉) :
    (∀ {K : Type} [Field K] (P : MvPolynomial E K), test P ∅ ≠ 0 →
      (∀ S ∈ L, 0 < 𝔉 S → test P S = 0) → τ L 𝔉 ≤ P.totalDegree) ∧
    (∀ (p d : ℕ), p.Prime → ∀ f : MvPolynomial E (ZMod p),
      test f ∅ = 0 → f.totalDegree ≤ d → (∀ S ∈ L, test f S = 0 → 𝔉 S ≤ 0) →
      τ L 𝔉 ≤ (p - 1) * d) := by
  sorry

/-- Lemma 14.3 (Group equations as polynomial tests). Suppose that for each summand of γ,
each value θ and each prime p dividing |G|, the indicator of that summand equalling θ
on L is represented over 𝔽ₚ by a polynomial of degree at most t. For each prime power
pᵉ exactly dividing |G| there is a Boolean test of degree at most t|G|(pᵉ−1).
All tests pass exactly when γ = ρ.
The proof constructs each test by checking equality in the corresponding primary component.
If γ(∅) = ρ and 𝔉(S) ≤ 0 whenever γ(S) = ρ, then τ = 0 for |G| = 1 and
τ ≤ t|G|(pᵉ−1) for |G| = pᵉ. -/
theorem groupEquationsAsPolynomialTests {E G : Type} [Fintype E] [DecidableEq E]
    [Fintype G] [AddCommGroup G] (L : Finset (Finset E)) (𝔉 : Finset E → ℝ)
    (h : PositiveSets L 𝔉) (ρ : G) (n t : ℕ) (term : Fin n → Finset E → G)
    (hind : ∀ j θ, ∀ p : ℕ, p.Prime → p ∣ Fintype.card G →
      ∃ P : MvPolynomial E (ZMod p), P.totalDegree ≤ t ∧
        ∀ S ∈ L, test P S = if term j S = θ then 1 else 0) :
    let γ := fun S ↦ ∑ j, term j S
    let m := Fintype.card G
    GroupTests L γ ρ t ∧
    (γ ∅ = ρ → (∀ S ∈ L, γ S = ρ → 𝔉 S ≤ 0) →
      (m = 1 → τ L 𝔉 = 0) ∧
      ∀ p e : ℕ, p.Prime → 0 < e → m = p ^ e → τ L 𝔉 ≤ t * m * (p ^ e - 1)) := by
  sorry

/-- Lemma 14.4 (Common values on the cube). For possibly repeated primes,
take at most k polynomials of degree at most d₀ over each prime field. At or above the
recursive dimension threshold some nonzero Boolean vector preserves every polynomial's value
at zero. Its support is the nonempty set X. -/
theorem commonValuesOnTheCube {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (d₀ k n : ℕ) (hn : cubeBound p d₀ k ≤ n) (count : Fin r → ℕ)
    (hk : ∀ i, count i ≤ k) (f : ∀ i, Fin (count i) → MvPolynomial (Fin n) (ZMod (p i)))
    (hd : ∀ i j, (f i j).totalDegree ≤ d₀) :
    ∃ X : Finset (Fin n), X.Nonempty ∧ ∀ i j, test (f i j) X = test (f i j) ∅ := by
  sorry

/-- Lemma 14.5 (Multilinear forms against a test in another characteristic).
Let A be d-linear over 𝔽ₚ, nonzero on each diagonal tuple of coordinate vectors. Each
polynomial test has degree at most dP and is nonzero at zero. With one test in a different
prime characteristic, s ≥ (8(dP+1))^d suffices for A and the test to be simultaneously
nonzero on a Boolean input. For tests over pairwise distinct prime fields different
from 𝔽ₚ, the same conclusion holds at or above the recursive threshold `tensorBound`. -/
theorem multilinearFormsAgainstATest (p d dP s : ℕ) (hp : p.Prime) (hd : 1 ≤ d)
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin s → ZMod p) (ZMod p))
    (hA : ∀ i : Fin s, A (fun _ ↦ Pi.single i 1) ≠ 0) :
    (∀ p' : ℕ, p'.Prime → p' ≠ p → ∀ P : MvPolynomial (Fin d × Fin s) (ZMod p'),
      P.totalDegree ≤ dP → test P ∅ ≠ 0 → (8 * (dP + 1)) ^ d ≤ s →
      ∃ X, formValue A X ≠ 0 ∧ test P X ≠ 0) ∧
    (∀ {l : ℕ} (q : Fin (l + 1) → ℕ), Function.Injective q →
      (∀ j, (q j).Prime ∧ q j ≠ p) →
      ∀ P : ∀ j, MvPolynomial (Fin d × Fin s) (ZMod (q j)),
        (∀ j, (P j).totalDegree ≤ dP ∧ test (P j) ∅ ≠ 0) → tensorBound q d dP ≤ s →
        ∃ X, formValue A X ≠ 0 ∧ ∀ j, test (P j) X ≠ 0) := by
  sorry

end GroupOptimization.DeltaModularIP
