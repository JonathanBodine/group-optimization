module

public import GroupOptimization.Statements.MatroidMinors
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Splitter. Seymour's Splitter Theorem and induced 3-separations

All matroids have ground sets in a common finite type of labels. A permutation of that
type can realize any isomorphism between two grounds. In a nested chain the first term
is a relabelled copy of the specified minor. Consecutive terms keep their common labels.
For an induced separation the labels on *both* shores of the chosen minor are fixed.
-/

@[expose] public section

namespace GroupOptimization.Splitter

open Set Matrix GroupOptimization.BinaryMatroids GroupOptimization.MatroidMinors
open scoped Classical

variable {α : Type}

/-- A class on the finite ambient alphabet is binary and closed under minors and relabelling. -/
def ClosedBinaryClass (C : Set (Matroid α)) : Prop :=
  ∀ M ∈ C, Binary M ∧ (∀ N, N.IsMinor M → N ∈ C) ∧
    ∀ σ : Equiv.Perm α, M.mapEquiv σ ∈ C

/-- A single-element extension or coextension of the labelled smaller matroid `L`. -/
def SingleStep (L H : Matroid α) : Prop :=
  ∃ e ∈ H.E, H.delete {e} = L ∨ H.contract {e} = L

/-- A proper minor of `M` is isomorphic to `N`. -/
def HasProperCopy (M N : Matroid α) : Prop :=
  ∃ σ : Equiv.Perm α, (N.mapEquiv σ).IsStrictMinor M

/-- A 3-connected member on at least six elements is a splitter if no 3-connected
member of the class has it as a proper minor, up to isomorphism. -/
def IsSplitter (C : Set (Matroid α)) (N : Matroid α) : Prop :=
  N ∈ C ∧ KConnected 3 N ∧ 6 ≤ N.E.ncard ∧
    ∀ M ∈ C, HasProperCopy M N → ¬ KConnected 3 M

/-- Truemper 7.2.1. The local tests exclude every 3-connected single-element extension
and coextension. For an `r`-spoke wheel they also exclude the wheel with `r + 1` spokes. -/
def SplitterCriterion (C : Set (Matroid α)) : Prop :=
  ∀ N ∈ C, KConnected 3 N → 6 ≤ N.E.ncard →
    (IsSplitter C N ↔
      (∀ H ∈ C, SingleStep N H → ¬ KConnected 3 H) ∧
      ∀ r, 3 ≤ r → IsWheelOfOrder r N → ∀ W ∈ C, ¬ IsWheelOfOrder (r + 1) W)

/-- A two-element step between consecutive wheels. The smaller wheel is a labelled
minor of the larger one. Wheel order counts spokes and the ground size is twice the order. -/
def WheelStep (L H : Matroid α) : Prop :=
  L.IsMinor H ∧ ∃ r, 3 ≤ r ∧ IsWheelOfOrder r L ∧ IsWheelOfOrder (r + 1) H

/-- Truemper 7.3.1, the nested-minor form of the Splitter Theorem. The chain has
terms numbered `0,…,t`. Step `i < t` goes from term `i` to term `i + 1`.
Its first `s` steps go between wheels. A nonwheel minor has `s = 0`. -/
def NestedSplitter : Prop :=
  ∀ (α : Type) [Fintype α] (M N : Matroid α), Binary M → KConnected 3 M →
    KConnected 3 N → 6 ≤ N.E.ncard → HasProperCopy M N →
    ∃ t : ℕ, 0 < t ∧ ∃ (s : Fin (t + 1)) (P : Fin (t + 1) → Matroid α),
      (∃ σ : Equiv.Perm α, N.mapEquiv σ = P 0) ∧ P (Fin.last t) = M ∧
      (∀ i, KConnected 3 (P i)) ∧ (¬ IsWheel N → s.val = 0) ∧
      ∀ i : Fin t, if i.val < s.val then WheelStep (P i.castSucc) (P i.succ)
        else SingleStep (P i.castSucc) (P i.succ)

/-! ## The obstruction displays for an induced separation (Truemper 6.3.20–6.3.24) -/

local notation "𝔽₂" => ZMod 2

variable {X Y X₁ X₂ Y₁ Y₂ : Type}

/-- The labelled column matroid of the binary standard representation `[I | B]`.
The left summand indexes basis elements (rows of `B`), the right summand nonbasis
elements (columns of `B`). The embedding labels exactly the ground of `N`. -/
def Displays (B : Matrix X Y 𝔽₂) (label : X ⊕ Y ↪ α) (N : Matroid α) : Prop :=
  N.E = range label ∧ ∀ U : Set (X ⊕ Y), N.Indep (label '' U) ↔
    LinearIndepOn 𝔽₂ (Sum.elim (fun x : X ↦ Pi.single x (1 : 𝔽₂)) B.col) U

/-- Some member of the class has this standard representation in some labelling. -/
def AdmitsDisplay (C : Set (Matroid α)) (B : Matrix X Y 𝔽₂) : Prop :=
  ∃ N ∈ C, ∃ label : X ⊕ Y ↪ α, Displays B label N

/-- The first shore is the set of labels for `X₁ ∪ Y₁` in display 6.3.12.
The other shore in the displayed minor consists of the labels for `X₂ ∪ Y₂`. -/
def firstShore (label : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α) : Set α :=
  range (fun i : X₁ ↦ label (.inl (.inl i))) ∪ range (fun j : Y₁ ↦ label (.inr (.inl j)))

/-- Display 6.3.23(c.1). The new row has old entries `[e | f]`, the new column
has old entries `[g / h]`, and their common entry is `a`. Over GF(2) a nonzero
vector is parallel to another precisely when they are equal. -/
def MixedCaseOne (A₁ : Matrix X₁ Y₁ 𝔽₂) (D : Matrix X₂ Y₁ 𝔽₂)
    (e : Y₁ → 𝔽₂) (f : Y₂ → 𝔽₂) (g : X₁ → 𝔽₂) (h : X₂ → 𝔽₂) (a : 𝔽₂) : Prop :=
  e ∉ Submodule.span 𝔽₂ (range D.row) ∧ f = 0 ∧ g = 0 ∧ h ≠ 0 ∧ a = 1 ∧
  (∀ i, e ≠ A₁.row i) ∧ ∀ j, A₁.col j ≠ 0 → e ≠ Pi.single j 1

/-- Display 6.3.23(c.2). Deleting column `j` preserves the rank of `D` precisely
when its column is spanned by the remaining columns. The augmented row `[e | a]`
and the rows of `[D | h]` use `Unit` for the new column index. -/
def MixedCaseTwo (A₁ : Matrix X₁ Y₁ 𝔽₂) (D : Matrix X₂ Y₁ 𝔽₂)
    (e : Y₁ → 𝔽₂) (f : Y₂ → 𝔽₂) (g : X₁ → 𝔽₂) (h : X₂ → 𝔽₂) (a : 𝔽₂) : Prop :=
  let v := Sum.elim g h
  g ≠ 0 ∧ h ∈ Submodule.span 𝔽₂ (range D.col) ∧ e ∈ Submodule.span 𝔽₂ (range D.row) ∧
  (f = 0 → e ≠ 0) ∧
  Sum.elim e (fun _ : Unit ↦ a) ∉ Submodule.span 𝔽₂ (range (fromCols D (replicateCol Unit h)).row) ∧
  (∀ j, D.col j ∈ Submodule.span 𝔽₂ (D.col '' {j}ᶜ) → v ≠ Sum.elim (A₁.col j) (D.col j)) ∧
  ∀ i, A₁.row i ∉ Submodule.span 𝔽₂ (range D.row) → v ≠ Pi.single (.inl i) 1

/-- The exclusion tests of Corollary 6.3.24. The old nonbasis block is
`B = [A₁ 0; D A₂]`. Append one row (6.3.21), one column (6.3.22), or both
(6.3.23). Each added row or column is indexed by a fresh `Unit` summand.
In the mixed display its bottom-right entry is the bit `a`. -/
def ExcludesObstructions (C : Set (Matroid α)) (A₁ : Matrix X₁ Y₁ 𝔽₂)
    (D : Matrix X₂ Y₁ 𝔽₂) (A₂ : Matrix X₂ Y₂ 𝔽₂) : Prop :=
  let B := fromBlocks A₁ 0 D A₂
  (∀ e f, e ∉ Submodule.span 𝔽₂ (range D.row) → f ≠ 0 →
    ¬ AdmitsDisplay C (fromRows B (replicateRow Unit (Sum.elim e f)))) ∧
  (∀ g h, g ≠ 0 → h ∉ Submodule.span 𝔽₂ (range D.col) →
    ¬ AdmitsDisplay C (fromCols B (replicateCol Unit (Sum.elim g h)))) ∧
  ∀ e f g h a, MixedCaseOne A₁ D e f g h a ∨ MixedCaseTwo A₁ D e f g h a →
    ¬ AdmitsDisplay C (fromBlocks B (replicateCol Unit (Sum.elim g h))
      (replicateRow Unit (Sum.elim e f)) (fun _ : Unit ↦ fun _ : Unit ↦ a))

/-- The first shore of an exact 3-separation of `M` meets the chosen minor
ground `N.E` in exactly `S`. The other shore therefore meets it in `N.E ∖ S`.
An induced 3-separation extending an exact one is exact by minor-monotonicity of λ. -/
def InducesThreeSeparation (N M : Matroid α) (S : Set α) : Prop :=
  ∃ T : Set α, IsExactSeparation 3 M T ∧ T ∩ N.E = S

/-- Truemper 6.3.24 for order three. In display 6.3.12 the four blocks of
indices `X₁, X₂, Y₁, Y₂` are each numbered from zero. Exclusion of the specified
one- and two-element extensions guarantees an induced separation for every
labelling of this display as a minor of a class member. -/
def InducedSeparationCriterion (C : Set (Matroid α)) : Prop :=
  ∀ (x₁ x₂ y₁ y₂ : ℕ) (A₁ : Matrix (Fin x₁) (Fin y₁) 𝔽₂)
    (D : Matrix (Fin x₂) (Fin y₁) 𝔽₂) (A₂ : Matrix (Fin x₂) (Fin y₂) 𝔽₂),
    ExcludesObstructions C A₁ D A₂ → ∀ M ∈ C, ∀ N : Matroid α, N.IsMinor M →
    ∀ label, Displays (fromBlocks A₁ 0 D A₂) label N → IsExactSeparation 3 N (firstShore label) →
      InducesThreeSeparation N M (firstShore label)

/-- Truemper 6.3.25 for order three. Contracting the opposite shore leaves no
loops, and deleting it leaves no coloops. In each 3-connected one-element
extension or coextension the new element may be put on that opposite shore.
Then every corresponding minor separation induces one in each 3-connected host. -/
def SingleElementSeparationCriterion (C : Set (Matroid α)) : Prop :=
  ∀ N ∈ C, KConnected 3 N → ∀ S, IsExactSeparation 3 N S →
    (∀ e ∈ S, ¬ (N.contract (N.E \ S)).IsLoop e ∧ ¬ (N.delete (N.E \ S)).IsColoop e) →
    (∀ H ∈ C, KConnected 3 H → SingleStep N H → IsSeparation 3 H S) →
    ∀ M ∈ C, KConnected 3 M → ∀ σ : Equiv.Perm α, (N.mapEquiv σ).IsMinor M →
      InducesThreeSeparation (N.mapEquiv σ) M (σ '' S)

/-- The splitter characterization, its nested chains, and the two sufficient
conditions for induced 3-separations on finite binary matroids. -/
def Statement : Prop :=
  NestedSplitter ∧ ∀ (α : Type) [Fintype α] (C : Set (Matroid α)), ClosedBinaryClass C →
    SplitterCriterion C ∧ InducedSeparationCriterion C ∧ SingleElementSeparationCriterion C

end GroupOptimization.Splitter
