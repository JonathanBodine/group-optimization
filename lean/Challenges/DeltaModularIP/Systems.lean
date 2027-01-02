module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Algorithms

/-!
# TU blocks coupled through a signed graph (Definition 3.1 and Section 3.3)

Use the same arrays in both forms. In edge form, columns outside the private
blocks are the edge columns. In Definition 3.1 the blocks cover all coordinates.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {n v : ℕ}

/-- Definition 3.1 (TU blocks coupled through a signed graph). Signed unit vector at vertex u. -/
def signedUnit (u : Fin v) (ε : ℤˣ) : Fin v → ℤ :=
  fun w ↦ if w = u then (ε : ℤ) else 0

/-- Definition 3.1 (TU blocks coupled through a signed graph) and Section 11. The zero vector is
included exactly when the list is grounded. Each vertex occurs at most once, with its specified
sign. -/
structure TerminalList (v : ℕ) where
  grounded : Bool
  sign : Fin v → Option ℤˣ

/-- Definition 3.1 (TU blocks coupled through a signed graph). The signed unit vectors and the
optional zero of Λ. -/
def TerminalList.entries (Λ : TerminalList v) : Set (Fin v → ℤ) :=
  {x | (Λ.grounded ∧ x = 0) ∨ ∃ u ε, Λ.sign u = some ε ∧ x = signedUnit u ε}

/-- Section 3.3. Count the nonzero terminals only. -/
def TerminalList.arity (Λ : TerminalList v) : ℕ :=
  (Finset.univ.filter fun u ↦ (Λ.sign u).isSome).card

/-- Definition 3.1 (TU blocks coupled through a signed graph). After the grounding bit, each
vertex has a presence bit and a negative-sign bit. The pair is `(false, false)` for absence,
`(true, false)` for a positive terminal and `(true, true)` for a negative terminal. -/
def TerminalList.input (Λ : TerminalList v) : Value :=
  .pair (.bit Λ.grounded) (.vec v fun u ↦
    .pair (.bit (Λ.sign u).isSome) (.bit (decide (Λ.sign u = some (-1)))))

/-- Definition 3.1 (TU blocks coupled through a signed graph). Private rows M, coupling rows P and
the column set and terminal list of each block. The sizes m, v and t count private rows, vertices
and blocks. -/
structure TUBlocks (n : ℕ) where
  m : ℕ
  v : ℕ
  t : ℕ
  M : Matrix (Fin m) (Fin n) ℤ
  P : Matrix (Fin v) (Fin n) ℤ
  part : Fin t → Finset (Fin n)
  Λ : Fin t → TerminalList v

namespace TUBlocks

variable (S : TUBlocks n)

/-- Definition 3.1 (TU blocks coupled through a signed graph). Restriction to the columns of a
block, retaining the harmless zero rows belonging to other blocks. -/
def block (i : Fin S.t) := S.M.submatrix id (Subtype.val : ↥(S.part i) → Fin n)

/-- Definition 3.1 (TU blocks coupled through a signed graph). Multiplication by this matrix
applies P after extension by zero. -/
def coupling (i : Fin S.t) := S.P.submatrix id (Subtype.val : ↥(S.part i) → Fin n)

/-- Definition 3.1 (TU blocks coupled through a signed graph). Disjoint nonempty TU blocks. Each
private row is supported in one block, hence M vanishes on the remaining columns. -/
def BlockDiagonal : Prop :=
  (∀ i, (S.part i).Nonempty ∧ TU (S.block i)) ∧
  Pairwise (fun i j ↦ Disjoint (S.part i) (S.part j)) ∧
  ∀ r, ∃ i, ∀ j ∉ S.part i, S.M r j = 0

/-- Definition 3.1 (TU blocks coupled through a signed graph) and Section 11. Every block circuit
maps to zero or a difference of two listed elements. In a grounded list zero is itself 0 − 0. -/
def TerminalCondition : Prop :=
  ∀ i z, Circuit (kernel (S.block i)) z →
    (S.coupling i) *ᵥ z = 0 ∨
      ∃ x ∈ (S.Λ i).entries, ∃ y ∈ (S.Λ i).entries, (S.coupling i) *ᵥ z = x - y

/-- Section 3.3. Edge columns are precisely the remaining coordinates. -/
def EdgeColumn (j : Fin n) : Prop := ∀ i, j ∉ S.part i

/-- Definition 3.1 (TU blocks coupled through a signed graph). The blocks partition all columns
and every list contains zero. -/
def System : Prop :=
  S.BlockDiagonal ∧ (∀ j, ∃ i, j ∈ S.part i) ∧
    (∀ i, (S.Λ i).grounded) ∧ S.TerminalCondition

/-- Definition 3.1 (TU blocks coupled through a signed graph). Independence requires full row rank
of the entire stack. -/
def Independent : Prop :=
  LinearIndependent ℚ (overQ (S.M.fromRows S.P)).row

/-- Definition 3.1 (TU blocks coupled through a signed graph). A true bit selects the kernel and a
false bit the row space. -/
def space (useKernel : Bool) : RationalSpace (Fin n) :=
  if useKernel then kernel (S.M.fromRows S.P) else row (S.M.fromRows S.P)

/-- Section 3.3. A zero, a signed unit, or a pair of signed units at distinct ends. -/
def EdgeShape (x : Fin v → ℤ) : Prop :=
  x = 0 ∨ (∃ u ε, x = signedUnit u ε) ∨
    ∃ u w ε ε', u ≠ w ∧ x = signedUnit u ε + signedUnit w ε'

/-- Section 3.3. Rank of P restricted to the kernel of the private block. -/
def couplingRank (i : Fin S.t) : ℕ :=
  finrank ℚ ((kernel (S.block i)).map (overQ (S.coupling i)).mulVecLin)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph)(ii). An independent
edge-form system, including the rank-two condition on each restricted coupling and the limit of
three terminals. -/
def EdgeForm : Prop :=
  S.Independent ∧ S.BlockDiagonal ∧
    (∀ j, S.EdgeColumn j → EdgeShape (S.P.col j)) ∧
    (∀ i, (S.Λ i).grounded ∧ (S.Λ i).arity ≤ 3 ∧ S.couplingRank i ≤ 2) ∧
    S.TerminalCondition

/-- Sections 3.2–3.3. Identify a candidate link by its source (block or edge
column), endpoints and end signs. Distinct sources give distinct parallel edges. -/
structure Link where
  source : Fin S.t ⊕ Fin n
  u : Fin S.v
  w : Fin S.v
  a : ℤˣ
  b : ℤˣ
  deriving Fintype

/-- Definition 3.1 (TU blocks coupled through a signed graph) and Section 3.3. Enumerate each
unordered pair once. For a block the terminals have signs a and −b, so the link has sign a(−b).
For an edge column the two end signs are a and b, so the link has sign −ab. -/
def IsLink (e : S.Link) : Prop :=
  e.u < e.w ∧
    match e.source with
    | .inl i => (S.Λ i).sign e.u = some e.a ∧ (S.Λ i).sign e.w = some (-e.b)
    | .inr j => S.EdgeColumn j ∧
        S.P.col j = signedUnit e.u e.a + signedUnit e.w e.b

/-- Definition 3.1 (TU blocks coupled through a signed graph) and Section 3.3. All pairs from each
list and all two-ended edge columns contribute links. Zero columns and half-edges contribute none.
-/
def linkGraph : SignedGraph (Fin S.v) {e : S.Link // S.IsLink e} where
  left e := e.val.u
  right e := e.val.w
  ε e := e.val.a
  ε' e := e.val.b

/-- Sections 3.3–3.4. An explicit system lists both matrices and, for each
block, its column mask and terminal data. The link graph is determined by these. -/
def input : Value :=
  .pair (.idx n) (.pair (.integerMatrix S.M) (.pair (.integerMatrix S.P)
    (.vec S.t fun i ↦ .pair (.mask (S.part i)) (S.Λ i).input)))

end TUBlocks

/-- Definition 3.1 (TU blocks coupled through a signed graph). The presence bit of each terminal
is readable independently of its optional sign. Each row repeats the presence bits in
`TerminalList.input`. When supplied, these rows cost words but add no mathematical input
dimension. -/
def TUBlocks.terminalMask {n : ℕ} (S : TUBlocks n) : Value :=
  .vec S.t fun i ↦ .vec S.v fun u ↦ .bit ((S.Λ i).sign u).isSome

end GroupOptimization.DeltaModularIP
