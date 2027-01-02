module

public import Challenges.DeltaModularIP.Shared.Ports

/-!
# Section 10. Approximation by TU blocks coupled through a signed graph

Basis vectors are rows here, so `Chart` and `IntegralBasis` apply to the transpose.
Sum tags distinguish physical elements from ports. `row₂ T` is the span of the rows of T
modulo two, while `bin (row T)` reduces the full lattice in their rational span.
For T = [2], the first space is zero and the second is all of 𝔽₂.

Let `N` be the displayed sum of dimensions and `w` the maximum initial register width.
`StrongRun` bounds charged time by `(N + 2)^d` and `BitRun` by `(N + w + 2)^d`.
Both bound the maximum register width by `(N + w + 2)^e` in the same oracle-free run.

## Correspondence with Appendix E in `Shared.Ports`

* Numbering a separator S by `Fin p` identifies `ApproxApp.allowed S` with `Approx.allowed p`.
  For p = 3 the coordinate sum is invariant under reordering. For p = 0 or 1 every word is allowed.
* For r ≤ 2, cast `Approx.J r` to ℚ and index its columns by the intervals of `ApproxApp.J r`.
  In zero-based order the lists are empty for r = 0, [0,0] for r = 1, and [0,0], [1,1], [0,1]
  for r = 2. The last interval gives the sum of the two unit columns.
* For a TU chart T with basis columns I, the identity submatrix makes I injective. Use I as
  an embedding and cast T to ℚ in `ApproxApp.chartGraph`. The pivots and nonzero entries are
  unchanged, so it gives the same graph on Y as `Approx.chartGraph T I`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

namespace Approx

variable {E Y : Type} {n k r v : ℕ}

/-- Definition 10.2 (Defect). A pair is exact when its defect is zero. -/
def Exact [Fintype E] (L : RationalSpace E) (V : BinarySpace E) := defect L V = 0

/-- Definition 10.2 (Defect). Use the same option on X for both spaces of the pair.
A true bit selects the section, a false bit the projection. -/
def optionAt {K : Type} [Field K] (U : Submodule K (E → K)) (X : Set E) (pin : Bool) :=
  if pin then sect U X else proj U X

/-- Lemma 10.3(a) (Spaces with μ = 1). A TU chart has integral rows that generate the
full lattice of L and reduce to generators of its binary space. -/
def ChartRows (L : RationalSpace E) (C : Matrix (Fin r) E ℚ) : Prop :=
  ∃ T : Matrix (Fin r) E ℤ, overQ T = C ∧
    Submodule.span ℤ (Set.range T.row) = lattice L ∧ row₂ T = bin L

/-- Lemma 10.3(c) (Spaces with μ = 1). A strongly polynomial test decides exactness.
`comparisonInput Bᵀ T` stores the integral row basis B as columns of Bᵀ, with the TU matrix T. -/
def ExactnessTest : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (B : Matrix (Fin r) (Fin n) ℤ) (T : Matrix (Fin s) (Fin n) ℤ),
    IntegralBasis Bᵀ L → TU T →
    StrongRun q d e (n + r + s) (comparisonInput Bᵀ T)
      (fun out ↦ out = .bit (decide (Exact L (row₂ T))))

/-- Lemma 10.5 (Tree with TU branches). Each element belongs to one node. Nodes can
own any number of elements, including zero, and have unrestricted degree. -/
structure ComparisonTree (n v : ℕ) where
  graph : SimpleGraph (Fin v)
  tree : graph.IsTree
  owner : Fin n → Fin v

namespace ComparisonTree

variable (T : ComparisonTree n v)

/-- Lemma 10.5 (Tree with TU branches). Elements on the u side after deleting edge uc. -/
def side (u c : Fin v) : Set (Fin n) :=
  {e | (T.graph.deleteEdges {s(u, c)}).Reachable u (T.owner e)}

/-- Lemma 10.5 (Tree with TU branches). The adjacency table and each element's owner. -/
def output : Value :=
  .pair (.vec v fun u ↦ .vec v fun w ↦ .bit (decide (T.graph.Adj u w)))
    (.vec n fun i ↦ .idx (T.owner i).val)

/-- Lemma 10.5(a)–(c) (Tree with TU branches). Each neighbor of c gives a branch with
its own TU matrix, even when the center output specifies Vᗮ. For branch j, the neighbor
`u j` has vertex index `(u j).val` in `Fin v` for `side`. Its natural number
`(u j).val.val` is stored with the branch matrix in `branchData`. -/
def NodeOutput (V : BinarySpace (Fin n)) (c : Fin v) (out : Value) : Prop :=
  ∃ (k : ℕ) (D : Ports n k) (u : Fin k ≃ T.graph.neighborSet c)
    (m : Fin k → ℕ) (B : ∀ j, Matrix (Fin (m j)) (D.Side j) ℤ)
    (V₀ : BinarySpace D.Center) (center : Value),
    D.Partition ∧ D.E₀ = {e | T.owner e = c} ∧ (∀ j, D.X j = T.side (u j).val c) ∧
    (∀ j, TU (B j)) ∧ D.Readings V₀ (fun j ↦ row₂ (B j)) ∧
    D.CenterOutput V V₀ (fun j ↦ row₂ (B j)) center ∧
    out = .pair center (.vec k fun j ↦ D.branchData j (u j).val.val (B j))

end ComparisonTree

section Substitution

variable {ι : Type} [Fintype ι] {Y : ι → Type} (B : ∀ i, Block (Y i))

/-- Lemma 10.7 (Substituting terminal coordinates). The rows of A⊕ and J index the
columns of C₀. The right summand indexes the untouched coordinates E₀. -/
abbrev Channels (E₀ : Type) := (Σ i, Fin (B i).r) ⊕ E₀

/-- Lemma 10.7 (Substituting terminal coordinates). The direct sum of Tᵢ, zero on E₀. -/
def privateCharts (E₀ : Type) : Matrix (Σ i, Fin (B i).b) ((Σ i, Y i) ⊕ E₀) ℤ :=
  (blockDiagonal' fun i ↦ (B i).T).fromCols 0

/-- Lemma 10.7 (Substituting terminal coordinates). A⊕ is the block diagonal sum of
the Aᵢ and the identity on E₀. -/
def terminalRows (E₀ : Type) : Matrix (Channels B E₀) ((Σ i, Y i) ⊕ E₀) ℤ :=
  fromBlocks (blockDiagonal' fun i ↦ (B i).A) 0 0 1

/-- Lemma 10.7 (Substituting terminal coordinates). The direct sum of the Jᵣ blocks
and the identity on E₀. -/
def intervalSum (E₀ : Type) :
    Matrix (Channels B E₀) ((Σ i, Fin (portCount (B i).r)) ⊕ E₀) ℤ :=
  fromBlocks (blockDiagonal' fun i ↦ J (B i).r) 0 0 1

/-- Lemma 10.7 (Substituting terminal coordinates). Nonzero absolute maximal minors
before normalization. Selecting any column twice gives determinant zero. -/
def maximalMinors {I E : Type} [Fintype I] [DecidableEq I] (M : Matrix I E ℤ) : Set ℕ :=
  {a | a ≠ 0 ∧ ∃ f : I → E, (M.submatrix id f).det.natAbs = a}

end Substitution

/-- Lemma 10.8 (Signing nested TU lifts). Multiply each column by its sign in Ξ. -/
def signColumns {I : Type} (T : Matrix I Y ℤ) (Ξ : Y → ℤˣ) : Matrix I Y ℤ :=
  Matrix.of fun i e ↦ T i e * (Ξ e : ℤ)

/-- Lemma 10.8 (Signing nested TU lifts). One signing realizes both prescribed lifts. -/
def Matches (B : Block Y) (U' U'' : RationalSpace Y) (Ξ : Y → ℤˣ) : Prop :=
  row (signColumns B.T Ξ) = U' ∧ row (signColumns B.stack Ξ) = U''

/-! ## The split and the graphic center in the proof of Theorem B -/

/-- Equation (10.2) (Cost of splitting). A side is bad if either option is inexact. -/
def Bad (L : RationalSpace E) (V : BinarySpace E) (X : Set E) [Fintype X] : Prop :=
  ∃ i, ¬ Exact (optionAt L X i) (optionAt V X i)

/-- Equation (10.2) (Cost of splitting). On two bad sides take every available exact
option. If only one side has one, use the same bit on the other side to complement the
inexact option. If neither side has one, use opposite bits. -/
def SplitChoice (L : RationalSpace E) (V : BinarySpace E) (X : Set E) [Fintype E]
    (i j : Bool) : Prop :=
  let left := fun a ↦ Exact (optionAt L X a) (optionAt V X a)
  let right := fun a ↦ Exact (optionAt L Xᶜ a) (optionAt V Xᶜ a)
  Bad L V X ∧ Bad L V Xᶜ ∧
    ((left i ∧ right j) ∨
     (left i ∧ (∀ a, ¬ right a) ∧ i = j) ∨
     (right j ∧ (∀ a, ¬ left a) ∧ i = j) ∨
     ((∀ a, ¬ left a) ∧ (∀ a, ¬ right a) ∧ i ≠ j))

namespace Ports

variable (D : Ports n k)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph). At the
center, both options of each branch are exact. -/
def ExactBranches (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) : Prop :=
  ∀ j, Exact (proj L (D.X j)) (proj V (D.X j)) ∧ Exact (sect L (D.X j)) (sect V (D.X j))

/-- Claim 10.A (Ports that the center can absorb). After any passage to duals, the
graphic center and TU branches join to V with the readings of Lemma 10.5 (Tree with TU branches).
Duality preserves the positive defect, regularity and edge orders. -/
def GraphicCenter (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (H₀ : Graph D.Center) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ¬ Exact L V ∧ Regular V ∧ D.Partition ∧ (∀ j, conn V (D.X j) ≤ 2) ∧
    D.ExactBranches L V ∧ D.PortEdges H₀ ∧ (∀ j, Regular (W j)) ∧
    D.Readings H₀.cut W ∧ D.Join V H₀.cut W

/-- Claim 10.A (Ports that the center can absorb). Cⱼ consists of readings of center
vectors supported on the j-th port set. -/
def absorbed (V₀ : BinarySpace D.Center) (j : Fin k) : Set (Fin (D.p j) → ZMod 2) :=
  {x | ∃ z ∈ V₀, Function.support z ⊆ Set.range (D.port j) ∧ x = z ∘ D.port j}

/-- Claim 10.A (Ports that the center can absorb). Number the ports vanishing on Cⱼ. -/
structure Retained (V₀ : BinarySpace D.Center) where
  p : Fin k → ℕ
  keep : ∀ j, Fin (p j) ↪ Fin (D.p j)
  range : ∀ j, Set.range (keep j) = {a | ∀ x ∈ D.absorbed V₀ j, x a = 0}

namespace Retained

variable {D} {V₀ : BinarySpace D.Center} (P : D.Retained V₀)

/-- Claim 10.A (Ports that the center can absorb). Update only the port counts. -/
def reduced : Ports n k := { D with p := P.p }

/-- Claim 10.A (Ports that the center can absorb). Project the center onto its physical
elements and the retained ports. -/
def center : BinarySpace P.reduced.Center :=
  V₀.map (read _ (Sum.map id (fun a ↦ ⟨a.1, P.keep a.1 a.2⟩)))

/-- Claim 10.A (Ports that the center can absorb). Delete the same ports in each branch. -/
def branch (W : ∀ j, BinarySpace (D.Side j)) (j : Fin k) : BinarySpace (P.reduced.Side j) :=
  (W j).map (read _ (Sum.map id (P.keep j)))

/-- Claim 10.A (Ports that the center can absorb). Restrict allowed readings to kept ports. -/
def readings (j : Fin k) := (allowed (D.p j)).map (read _ (P.keep j))

end Retained

/-- Claim 10.A(c) (Ports that the center can absorb). Physical parts give the projection.
Those attainable with zero port readings give the section. -/
def PhysicalParts (V : BinarySpace (Fin n)) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ j, proj V (D.X j) = (W j).map (read _ Sum.inl) ∧
    ∀ x, x ∈ sect V (D.X j) ↔ ∃ w ∈ W j, x = w ∘ Sum.inl ∧ ∀ a, w (.inr a) = 0

/-- Claim 10.A(d) (Ports that the center can absorb) and Claim 10.B(a) (Components).
Every center vector extends to a tuple of the join. -/
def Extends (V₀ : BinarySpace D.Center) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ z ∈ V₀, ∃ w, D.Tuple V₀ W z w

end Ports

/-- Claim 10.B (Components). Physical parts and charts for the branches in Step 2
and for their components in Step 3. -/
structure Charts (n k : ℕ) where
  X : Fin k → Set (Fin n)
  block : ∀ i, Block ↥(X i)

namespace Charts

variable (C : Charts n k)

/-- Claim 10.B (Components). Order the ports as in Jᵣ, with the basis ports first. -/
def ports (E₀ : Set (Fin n)) : Ports n k :=
  ⟨E₀, C.X, fun i ↦ portCount (C.block i).r⟩

/-- Claim 10.B (Components). The binary row space of the chart including its ports. -/
def spaces (i : Fin k) := row₂ (C.block i).withPorts

/-- Claim 10.B (Components). Step 2 uses the conclusions of Step 1 after renaming
the projected spaces. The branch chart need not yet be connected. -/
def BranchCharts (E₀ : Set (Fin n)) (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (H₀ : Graph (C.ports E₀).Center) : Prop :=
  (C.ports E₀).GraphicCenter L V H₀ C.spaces ∧
  (C.ports E₀).PhysicalParts V C.spaces ∧ (C.ports E₀).Extends H₀.cut C.spaces ∧
  ∀ i, let B := C.block i
       TUChart B.T B.I ∧ B.r ≤ 2 ∧ (∀ a b, B.A a (B.I b) = 0) ∧ TU B.withPorts

end Charts

/-- Claim 10.B (Components). A connected component of a branch chart inherits the physical
columns in the image of `incl` and the rows with pivots there. The port map `copy` identifies
each copy with its original. In rank one the retained J column factors the restriction of A.
In rank two all three columns are copied in order. -/
def Component {X Y : Type} [Fintype Y] (B : Block X) (B' : Block Y)
    (incl : Y ↪ X) (copy : Fin (portCount B'.r) ↪ Fin (portCount B.r)) : Prop :=
  (∃ x : X, Set.range incl = {y | (chartGraph B.T B.I).Reachable x y}) ∧
  (∃ f : Fin B'.b ↪ Fin B.b, Set.range f = {i | B.I i ∈ Set.range incl} ∧
    (∀ i, incl (B'.I i) = B.I (f i)) ∧ B'.T = B.T.submatrix f incl) ∧
  B'.r = (overQ (B.A.submatrix id incl)).rank ∧
  (B'.r = 1 → ∀ i a t y, B.A i (incl y) = J B.r i (copy t) * B'.A a y) ∧
  (B'.r = 2 → B.r = 2 ∧ (∀ t, (copy t).val = t.val) ∧
    ∀ i a, i.val = a.val → ∀ y, B.A i (incl y) = B'.A a y)

/-- Claim 10.B (Components). The components partition the branch elements. Each has a
parent branch, the same physical labels and its own copies of the kept ports. -/
structure Components {l : ℕ} (C : Charts n k) (Y : Charts n l) (E₀ : Set (Fin n)) where
  parts : (Y.ports E₀).Partition
  parent : Fin l → Fin k
  incl : ∀ i, ↥(Y.X i) ↪ ↥(C.X (parent i))
  labels : ∀ i y, (incl i y).val = y.val
  copy : ∀ i, Fin (portCount (Y.block i).r) ↪ Fin (portCount (C.block (parent i)).r)
  component : ∀ i, Component (C.block (parent i)) (Y.block i) (incl i) (copy i)

namespace Components

variable {l : ℕ} {C : Charts n k} {Y : Charts n l} {E₀ : Set (Fin n)} (P : Components C Y E₀)

/-- Claim 10.B (Components). The original center edge of a physical edge or port copy. -/
def original : (Y.ports E₀).Center → (C.ports E₀).Center :=
  Sum.map id fun a ↦ ⟨P.parent a.1, P.copy a.1 a.2⟩

/-- Claim 10.B (Components). Replace the old port edges by parallel copies with their
original endpoints. -/
def graph (H₀ : Graph (C.ports E₀).Center) : Graph (Y.ports E₀).Center :=
  ⟨H₀.vertices, H₀.left ∘ P.original, H₀.right ∘ P.original⟩

end Components

end Approx

open Approx

/-- Lemma 10.1 (Splitting the symmetric distance). Projecting onto X and taking
the section on its complement costs at most the original symmetric distance. -/
theorem splittingSymmetricDistance {K E : Type} [Field K] [Fintype E]
    (U U' : Submodule K (E → K)) (X : Set E) :
    dsym (proj U X) (proj U' X) + dsym (sect U Xᶜ) (sect U' Xᶜ) ≤ dsym U U' := by
  sorry

/-- Equation (10.1) (Rank loss). Each dimension lost on projecting the binary
reduction contributes another factor of two to the product of the two ratios. -/
theorem rankLossProduct {E : Type} [Fintype E] (L : RationalSpace E) (X : Set E) :
    2 ^ (finrank ℚ (proj L X) - finrank (ZMod 2) (proj (bin L) X)) *
      μ (proj L X) * μ (sect L Xᶜ) ≤ μ L := by
  sorry

/-- Lemma 10.3 (Spaces with μ = 1). Some chart is TU iff every chart is TU iff
μ = 1. Then any chart generates the lattice and reduces to the binary space.
Projections and sections preserve μ = 1 and commute with binary reduction.
Exactness can be decided in strongly polynomial time. -/
theorem spacesWithMuOne :
    (∀ {E : Type} [Fintype E] (L : RationalSpace E),
      (μ L = 1 ↔ ∃ (r : ℕ) (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ ∧ C.IsTotallyUnimodular) ∧
      (μ L = 1 ↔ ∀ {r : ℕ} (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ → C.IsTotallyUnimodular) ∧
      (μ L = 1 → ∀ {r : ℕ} (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ → ChartRows L C) ∧
      (μ L = 1 → ∀ X : Set E, μ (proj L X) = 1 ∧ μ (sect L X) = 1 ∧
        bin (proj L X) = proj (bin L) X ∧ bin (sect L X) = sect (bin L) X)) ∧
    ExactnessTest := by
  sorry

/-- Lemma 10.4 (Splitting the defect). The defects of the projection on X
and the section on its complement sum to at most the defect of the pair. -/
theorem splittingDefect {E : Type} [Fintype E] (L : RationalSpace E) (V : BinarySpace E)
    (X : Set E) :
    defect (proj L X) (proj V X) + defect (sect L Xᶜ) (sect V Xᶜ) ≤ defect L V := by
  sorry

/-- Lemma 10.5 (Tree with TU branches). Given a TU matrix T with n > 0 columns and
binary row space V, assign the columns to a tree with O(n) nodes and cut order at most two.
At any node, construct TU branches with zero, one or three ports each. The center and each
branch realize exactly the allowed readings. The physical part determines each branch vector.
In the first case the center represents a parallel extension of R₁₀, there are no port
triples and the join is V. In the second the center is a graph cut space with nonloops
for singletons and triangles for triples. The join is V or, with recoded branch kernels,
Vᗮ. Both constructions take polynomial bit time.

The tree program takes `(n, T)` because a zero-row array loses its column count. The node
program takes `((n, T), (out, c))`, where `out` gives the adjacency table and column owners
and c is the requested node number. The node program's size includes the v nodes of the tree. -/
theorem treeWithTUBranches :
    ∃ (C : ℕ) (tree node : Program) (d e : ℕ), ∀ {r n : ℕ}
      (T : Matrix (Fin r) (Fin n) ℤ), 0 < n → TU T →
      let input := Value.pair (.idx n) (.integerMatrix T)
      BitRun tree d e (r + n) input fun out ↦
        ∃ (v : ℕ) (S : ComparisonTree n v), out = S.output ∧ v ≤ C * n ∧
          (∀ u w, S.graph.Adj u w → conn (row₂ T) (S.side u w) ≤ 2) ∧
          ∀ c : Fin v, BitRun node d e (r + n + v) (.pair input (.pair out (.idx c.val)))
            (S.NodeOutput (row₂ T) c) := by
  sorry

/-- Lemma 10.6 (Terminal test). Let T be a TU chart with basis columns I. The rational
matrix A has r ≤ 2 rows and vanishes on I. Then the block matrix with rows [T 0] and
[A Jᵣ] is TU exactly when Az is zero or a signed column of Jᵣ for every circuit z of T. -/
theorem terminalTest {Y : Type} [Fintype Y] {b r : ℕ} (T : Matrix (Fin b) Y ℤ)
    (I : Fin b → Y) (A : Matrix (Fin r) Y ℚ) (hT : TUChart T I) (hr : r ≤ 2)
    (hA : ∀ i j, A i (I j) = 0) :
    (fromBlocks (overQ T) 0 A (overQ (J r))).IsTotallyUnimodular ↔
      ∀ z, Circuit (kernel T) z →
        let a := A *ᵥ (fun e ↦ (z e : ℚ))
        a = 0 ∨ ∃ t, a = (overQ (J r)).col t ∨ a = -(overQ (J r)).col t := by
  sorry

/-- Lemma 10.7 (Substituting terminal coordinates). In each block the TU chart Tᵢ is
connected, Aᵢ has at most two rows and vanishes on the pivots, the stack has full row
rank and adjoining the ports gives a TU matrix. The sum tags keep the blocks and E₀ disjoint.
For any integral C₀ of full row rank, stacking T above C₀A⊕ gives a matrix of full row rank
with the same set of nonzero absolute maximal minors as C₀J. The map C₀A⊕ sends each
circuit of Tᵢ to zero or a signed column of C₀J from block i. -/
theorem substitutingTerminalCoordinates {ι E₀ : Type} [Fintype ι] [Fintype E₀]
    {Y : ι → Type} [∀ i, Fintype (Y i)] (B : ∀ i, Block (Y i)) (hB : ∀ i, (B i).Good)
    {s : ℕ} (C₀ : Matrix (Fin s) (Channels B E₀) ℤ) (hC : LinearIndependent ℚ (overQ C₀).row) :
    let P := C₀ * terminalRows B E₀
    let M := (privateCharts B E₀).fromRows P
    let N := C₀ * intervalSum B E₀
    LinearIndependent ℚ (overQ M).row ∧
    (∀ i z, Circuit (kernel (B i).T) z →
      let a := (P.submatrix id (fun e ↦ Sum.inl ⟨i, e⟩)) *ᵥ z
      a = 0 ∨ ∃ t, a = N.col (.inl ⟨i, t⟩) ∨ a = -N.col (.inl ⟨i, t⟩)) ∧
    maximalMinors M = maximalMinors N := by
  sorry

/-- Lemma 10.8 (Signing nested TU lifts). Take a connected TU chart T and at most two
extra rows A vanishing on its pivots. Assume the stack T̂ of T above A has full row rank
and adjoining the ports gives a TU matrix. Let U' ≤ U'' have μ = 1 and the same binary
reductions as row T and row T̂, respectively. Every column signing carrying row T onto U'
carries row T̂ onto U''. Such a signing exists and can be found in polynomial bit time.
The input `(n, (T, S))` gives T and a TU basis S of U'. The size counts their rows and common
column count n, supplied even for empty matrices. Each output bit marks a negative column sign. -/
theorem signingNestedTULifts :
    (∀ {Y : Type} [Fintype Y] (B : Block Y) (U' U'' : RationalSpace Y),
      B.Good → Nested B U' U'' →
      (∀ Ξ, row (signColumns B.T Ξ) = U' → row (signColumns B.stack Ξ) = U'') ∧
      ∃ Ξ, Matches B U' U'' Ξ) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (B : Block (Fin n))
      (U' U'' : RationalSpace (Fin n)) (S : Matrix (Fin s) (Fin n) ℤ),
      B.Good → Nested B U' U'' → TU S → IntegralBasis Sᵀ U' →
      BitRun q d e (n + B.b + s)
        (.pair (.idx n) (.pair (.integerMatrix B.T) (.integerMatrix S))) fun out ↦
          ∃ Ξ, Matches B U' U'' Ξ ∧ out = .vec n (fun i ↦ .bit (decide (Ξ i = -1))) := by
  sorry

/-- Theorem 10.9 (Approximation by a signed incidence matrix). Given an integral row
basis of U on the edges of a multigraph H and rational relations ρ orthogonal to U,
suppose the nonloops in each support meet at most ω vertices. For an absolute integer
c₀ > 0 put β' = dist (bin U) H.cut + ⌊log₂ μ(U)⌋ and K' = c₀(ω + 1)β'.
A strongly polynomial algorithm constructs a rooted signed incidence matrix P on a subset
of the vertices. Loops have zero columns and other columns are supported exactly on their
retained ends. The pair graph has at most K' vertex-disjoint unbalanced cycles, Pρ = 0 for
each ρ, dist U (row P) ≤ K' and μ(row P) ≤ 2^K'. Size counts edges, rows, vertices and relations.
The input omits ω, β' and μ. Even without relations, distance linear in β' can be necessary. -/
theorem approximationBySignedIncidence :
    (∃ (c₀ : ℕ) (q : Program) (d e : ℕ), 0 < c₀ ∧ ∀ {n r m : ℕ}
      (B : Matrix (Fin r) (Fin n) ℤ) (H : Graph (Fin n)) (R : Fin m → IP.Fractions n)
      (ω : ℕ), LinearIndependent ℚ (overQ B).row →
      (∀ i, (R i).val ∈ dual (row B)) → (∀ i, (H.touched (R i).val).ncard ≤ ω) →
      let K' := c₀ * (ω + 1) * H.β' (row B)
      StrongRun q d e (n + r + H.vertices + m) (H.liftInput B R)
        (H.LiftOutput (row B) R K')) ∧
    Graph.LinearLowerBound := by
  sorry

/-- Equation (10.2) (Cost of splitting). For an inexact pair with L ≠ 0 and regular V, take
the prescribed options on two bad sides of a cut of order at most two. For any R' and R'',
including recursive outputs, the distance from L to their direct sum is at most the sum of
the two distances from the chosen minors to R' and R'' plus `2 + defect L V`. -/
theorem approximationSplitCost {E : Type} [Fintype E] (L : RationalSpace E)
    (V : BinarySpace E) (hV : Regular V) (hL : L ≠ ⊥) (h : ¬ Exact L V)
    (X : Set E) (order : conn V X ≤ 2) (i j : Bool) (choice : SplitChoice L V X i j)
    (R' : RationalSpace X) (R'' : RationalSpace ↥(Xᶜ)) :
    dist L (cutSum X R' R'') ≤ 2 + defect L V +
      dist (optionAt L X i) R' + dist (optionAt L Xᶜ j) R'' := by
  sorry

/-- Claim 10.A (Ports that the center can absorb), Step 1 of Theorem B.
Assume the inexact pair with regular comparison, the graphic center and
its exact branches of order at most two, after any duality,
and retain the coordinates vanishing on Cⱼ. The projected spaces still join to
V, have precisely the projected readings, realize the projections and sections,
and allow every center vector to extend. -/
theorem absorbingCenterPorts {n k : ℕ} (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (D : Ports n k) (H₀ : Graph D.Center) (W : ∀ j, BinarySpace (D.Side j))
    (h : D.GraphicCenter L V H₀ W) (P : D.Retained H₀.cut) :
    let D' := P.reduced
    let V₀' := P.center
    let W' := P.branch W
    D'.Join V V₀' W' ∧
    (∀ j, V₀'.map (read _ (D'.port j)) = P.readings j ∧
      (W' j).map (read _ Sum.inr) = P.readings j ∧ D'.Determined j (W' j)) ∧
    D'.PhysicalParts V W' ∧ D'.Extends V₀' W' := by
  sorry

/-- Claim 10.B (Components), Step 3 of Theorem B. Assume the inexact pair,
regular comparison, graphic center with exact branches of order at most two
and normalized branch charts after Step 1. Split the charts
into components with their port copies as in Step 3. The new join is V, every
cut vector extends, and the component charts give the sections and projections.
The physical part determines each component vector. -/
theorem componentPortCopies {n k l : ℕ} (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (E₀ : Set (Fin n)) (C : Charts n k) (H₀ : Graph (C.ports E₀).Center)
    (h : C.BranchCharts E₀ L V H₀) (Y : Charts n l) (P : Components C Y E₀) :
    let D := Y.ports E₀
    let H := P.graph H₀
    (D.Join V H.cut Y.spaces ∧ D.Extends H.cut Y.spaces) ∧
    ∀ i, sect V (Y.X i) = bin (row (Y.block i).T) ∧
      proj V (Y.X i) = bin (row (Y.block i).stack) ∧ D.Determined i (Y.spaces i) := by
  sorry

/-- Lemma 10.10 (Small charts at fixed μ). For fixed D ≥ 1 and an integral row basis B of L
with μ(L) ≤ D, compute in strongly polynomial time a chart whose reduction is a basis of `bin L`.
Entries a/b are in lowest terms with |a| ≤ D and odd 1 ≤ b ≤ D. The input `(n, B)` gives the
column count even if B has no rows. The program and degrees d and e may depend on D. -/
theorem smallChartsAtFixedMu (D : ℕ) (hD : 1 ≤ D) :
    ∃ (q : Program) (d e : ℕ), ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ),
      LinearIndependent ℚ (overQ B).row → μ (row B) ≤ D →
      StrongRun q d e (r + n) (.pair (.idx n) (.integerMatrix B)) (SmallCharts D (row B) r) := by
  sorry

end GroupOptimization.DeltaModularIP
