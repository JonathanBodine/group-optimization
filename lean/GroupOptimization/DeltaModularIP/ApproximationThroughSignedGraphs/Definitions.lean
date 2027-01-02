import Challenges.DeltaModularIP.Shared.Ports
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds

/-!
# Section 10. Approximation by TU blocks coupled through a signed graph

Basis matrices in this section are written in rows. Thus the shared predicates
`Chart` and `IntegralBasis` apply to the transpose. In a disjoint union of
coordinates the summand tags distinguish physical elements from ports.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

namespace Approx

variable {E Y F : Type} {n k r b v : ℕ}

/-- Definition 10.2. An exact pair has zero defect. -/
def Exact [Fintype E] (L : RationalSpace E) (V : BinarySpace E) := defect L V = 0

/-- Definition 10.2. The two options on X, with the same operation on both spaces.
A true bit takes the section, a false bit the projection. -/
def optionAt {K : Type} [Field K] (U : Submodule K (E → K)) (X : Set E) (pin : Bool) :=
  if pin then sect U X else proj U X

/-- Lemma 10.3(a). A TU chart is integral, and its rows generate the full
lattice and give the binary reduction upon reducing the entries. -/
def ChartRows (L : RationalSpace E) (C : Matrix (Fin r) E ℚ) : Prop :=
  ∃ T : Matrix (Fin r) E ℤ, overQ T = C ∧
    Submodule.span ℤ (Set.range T.row) = lattice L ∧ row₂ T = bin L

/-- Lemma 10.3(c). One strong polynomial test for exactness, given the basis
and the comparison. The output bit is true exactly for an exact pair. -/
def ExactnessTest : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (B : Matrix (Fin r) (Fin n) ℤ) (T : Matrix (Fin s) (Fin n) ℤ),
    IntegralBasis Bᵀ L → TU T →
    StrongRun q d e (n + r + s) (comparisonInput Bᵀ T)
      (fun out ↦ out = .bit (decide (Exact L (row₂ T))))

/-- Lemma 10.5. The tree can have internal elements, empty nodes and
unbounded degrees. Each physical element has a unique owner. -/
structure ComparisonTree (n v : ℕ) where
  graph : SimpleGraph (Fin v)
  tree : graph.IsTree
  owner : Fin n → Fin v

namespace ComparisonTree

variable (T : ComparisonTree n v)

/-- Lemma 10.5. Elements on the u side after removing the tree edge uc. -/
def side (u c : Fin v) : Set (Fin n) :=
  {e | (T.graph.deleteEdges {s(u, c)}).Reachable u (T.owner e)}

/-- Lemma 10.5. The adjacency table and the node of each element. -/
def output : Value :=
  .pair (.vec v fun u ↦ .vec v fun w ↦ .bit (decide (T.graph.Adj u w)))
    (.vec n fun i ↦ .idx (T.owner i).val)

/-- Lemma 10.5(a)–(c). The branches at c are numbered by the neighbors of c.
Each comes with its own TU matrix, also when the given output specifies Vᗮ. -/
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

/-- Lemma 10.7. Rows of A⊕ and J, hence columns of C₀. The right summand
indexes the untouched coordinates E₀. -/
abbrev Channels (E₀ : Type) := (Σ i, Fin (B i).r) ⊕ E₀

/-- Lemma 10.7. Block diagonal sum of the private charts with zeros on E₀. -/
def privateCharts (E₀ : Type) : Matrix (Σ i, Fin (B i).b) ((Σ i, Y i) ⊕ E₀) ℤ :=
  (blockDiagonal' fun i ↦ (B i).T).fromCols 0

/-- Lemma 10.7. A⊕, with the identity on the remaining coordinates. -/
def terminalRows (E₀ : Type) : Matrix (Channels B E₀) ((Σ i, Y i) ⊕ E₀) ℤ :=
  fromBlocks (blockDiagonal' fun i ↦ (B i).A) 0 0 1

/-- Lemma 10.7. Direct sum of the J matrices, with the identity on E₀. -/
def intervalSum (E₀ : Type) :
    Matrix (Channels B E₀) ((Σ i, Fin (portCount (B i).r)) ⊕ E₀) ℤ :=
  fromBlocks (blockDiagonal' fun i ↦ J (B i).r) 0 0 1

/-- Lemma 10.7. Nonzero absolute maximal minors before normalization.
Selecting a repeated column can contribute only zero. -/
def maximalMinors {I E : Type} [Fintype I] [DecidableEq I] (M : Matrix I E ℤ) : Set ℕ :=
  {a | a ≠ 0 ∧ ∃ f : I → E, (M.submatrix id f).det.natAbs = a}

end Substitution

/-- Lemma 10.8. The signs are the diagonal entries of Ξ. -/
def signColumns {I : Type} (T : Matrix I Y ℤ) (Ξ : Y → ℤˣ) : Matrix I Y ℤ :=
  Matrix.of fun i e ↦ T i e * (Ξ e : ℤ)

/-- Lemma 10.8. A signing carries both row spaces onto the prescribed lifts. -/
def Matches (B : Block Y) (U' U'' : RationalSpace Y) (Ξ : Y → ℤˣ) : Prop :=
  row (signColumns B.T Ξ) = U' ∧ row (signColumns B.stack Ξ) = U''

/-! ## The split and the graphic center in the proof of Theorem B -/

/-- Equation (10.2). A side is bad if at least one option is inexact. -/
def Bad (L : RationalSpace E) (V : BinarySpace E) (X : Set E) [Fintype X] : Prop :=
  ∃ i, ¬ Exact (optionAt L X i) (optionAt V X i)

/-- Equation (10.2). On two bad sides take any available exact options.
If just one side has one, take on the other side the option complementary
to the inexact option, thus the same bit. With neither exact use opposite bits. -/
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

/-- Theorem B, center case. Both options of each branch are exact. -/
def ExactBranches (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) : Prop :=
  ∀ j, Exact (proj L (D.X j)) (proj V (D.X j)) ∧ Exact (sect L (D.X j)) (sect V (D.X j))

/-- Claim 10.A. After any passage to duals the center is graphic, the branches
are TU, and the join uses the specified port readings of Lemma 10.5.
Duality preserves the positive defect, regularity and edge orders. -/
def GraphicCenter (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (H₀ : Graph D.Center) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ¬ Exact L V ∧ Regular V ∧ D.Partition ∧ (∀ j, conn V (D.X j) ≤ 2) ∧
    D.ExactBranches L V ∧ D.PortEdges H₀ ∧ (∀ j, Regular (W j)) ∧
    D.Readings H₀.cut W ∧ D.Join V H₀.cut W

/-- Claim 10.A. Cⱼ consists of the readings that can be supplied by center
vectors supported entirely on the j-th port set. -/
def absorbed (V₀ : BinarySpace D.Center) (j : Fin k) : Set (Fin (D.p j) → ZMod 2) :=
  {x | ∃ z ∈ V₀, Function.support z ⊆ Set.range (D.port j) ∧ x = z ∘ D.port j}

/-- Claim 10.A. A numbering of precisely the port coordinates vanishing on Cⱼ. -/
structure Retained (V₀ : BinarySpace D.Center) where
  p : Fin k → ℕ
  keep : ∀ j, Fin (p j) ↪ Fin (D.p j)
  range : ∀ j, Set.range (keep j) = {a | ∀ x ∈ D.absorbed V₀ j, x a = 0}

namespace Retained

variable {D} {V₀ : BinarySpace D.Center} (P : D.Retained V₀)

/-- Claim 10.A. The new port sets, keeping all physical elements. -/
def reduced : Ports n k := { D with p := P.p }

/-- Claim 10.A. Delete the other ports at the center. -/
def center : BinarySpace P.reduced.Center :=
  V₀.map (read _ (Sum.map id (fun a ↦ ⟨a.1, P.keep a.1 a.2⟩)))

/-- Claim 10.A. Delete the same ports in the corresponding branches. -/
def branch (W : ∀ j, BinarySpace (D.Side j)) (j : Fin k) : BinarySpace (P.reduced.Side j) :=
  (W j).map (read _ (Sum.map id (P.keep j)))

/-- Claim 10.A. The new allowed values are the image of the old ones. -/
def readings (j : Fin k) := (allowed (D.p j)).map (read _ (P.keep j))

end Retained

/-- Claim 10.A(c). All physical parts give the projection, and exactly the
physical parts attainable at zero readings give the section. -/
def PhysicalParts (V : BinarySpace (Fin n)) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ j, proj V (D.X j) = (W j).map (read _ Sum.inl) ∧
    ∀ x, x ∈ sect V (D.X j) ↔ ∃ w ∈ W j, x = w ∘ Sum.inl ∧ ∀ a, w (.inr a) = 0

/-- Claims 10.A(d) and 10.B(a). Every center vector extends to a join tuple. -/
def Extends (V₀ : BinarySpace D.Center) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ z ∈ V₀, ∃ w, D.Tuple V₀ W z w

end Ports

/-- Claim 10.B. A family of physical parts and charts. It is used for the
branches of Step 2 and then for their components in Step 3. -/
structure Charts (n k : ℕ) where
  X : Fin k → Set (Fin n)
  block : ∀ i, Block ↥(X i)

namespace Charts

variable (C : Charts n k)

/-- Claim 10.B. Order the ports as in Jᵣ, with the basis ports first. -/
def ports (E₀ : Set (Fin n)) : Ports n k :=
  ⟨E₀, C.X, fun i ↦ portCount (C.block i).r⟩

/-- Claim 10.B. The binary row space of the full chart, including the ports. -/
def spaces (i : Fin k) := row₂ (C.block i).withPorts

/-- Claim 10.B. Step 2 uses the conclusion of Step 1 after renaming the
projected spaces. The branch chart need not yet be connected. -/
def BranchCharts (E₀ : Set (Fin n)) (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (H₀ : Graph (C.ports E₀).Center) : Prop :=
  (C.ports E₀).GraphicCenter L V H₀ C.spaces ∧
  (C.ports E₀).PhysicalParts V C.spaces ∧ (C.ports E₀).Extends H₀.cut C.spaces ∧
  ∀ i, let B := C.block i
       TUChart B.T B.I ∧ B.r ≤ 2 ∧ (∀ a b, B.A a (B.I b) = 0) ∧ TU B.withPorts

end Charts

/-- Claim 10.B. One connected component of the parent chart. The inclusion
identifies its physical columns, and the selected rows are precisely those
with pivots on the component. The port map identifies each copy with its
original. In rank one the single retained J column factors the restricted A.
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

/-- Claim 10.B. The components partition the branch elements. Each has a
parent branch, the same physical labels and its own copies of the kept ports. -/
structure Components {l : ℕ} (C : Charts n k) (Y : Charts n l) (E₀ : Set (Fin n)) where
  parts : (Y.ports E₀).Partition
  parent : Fin l → Fin k
  incl : ∀ i, ↥(Y.X i) ↪ ↥(C.X (parent i))
  labels : ∀ i y, (incl i y).val = y.val
  copy : ∀ i, Fin (portCount (Y.block i).r) ↪ Fin (portCount (C.block (parent i)).r)
  component : ∀ i, Component (C.block (parent i)) (Y.block i) (incl i) (copy i)

namespace Components

variable {l : ℕ} {C : Charts n k} {Y : Charts n l} {E₀ : Set (Fin n)}
  (P : Components C Y E₀)

/-- Claim 10.B. The original center edge corresponding to a physical edge
or a new port copy. -/
def original : (Y.ports E₀).Center → (C.ports E₀).Center :=
  Sum.map id fun a ↦ ⟨P.parent a.1, P.copy a.1 a.2⟩

/-- Claim 10.B. Delete the old port edges and insert the parallel copies
with their original ends. -/
def graph (H₀ : Graph (C.ports E₀).Center) : Graph (Y.ports E₀).Center :=
  ⟨H₀.vertices, H₀.left ∘ P.original, H₀.right ∘ P.original⟩

end Components
end Approx
end GroupOptimization.DeltaModularIP
end
