module

public import GroupOptimization.Statements.Decomposition
public import GroupOptimization.Statements.TriangleSums
public import GroupOptimization.Statements.SignedSums
public import GroupOptimization.Statements.StarRefinement
public import GroupOptimization.Statements.TreePaths

/-!
# TableauTests. Ranks in proper sums and network tests for TU tableaux

The matroids of a sum share a finite ambient label type. A cut is specified by
its first shore within the ground set. In a normalized tableau `[I | B]`, labels
start at zero, with the `r` basis labels first and the `s` nonbasis labels last.
Both graph displays use this primal order, including when the tree is dual.
-/

@[expose] public section

namespace GroupOptimization.TableauTests

open GroupOptimization.BinaryMatroids (rank connectivity IsCycle IsKSum KConnected IsExactSeparation Regular tableau)
open GroupOptimization.GraphicMatroids (Graphic Cographic)
open GroupOptimization.Polyhedra (Mat Digraph TotallyUnimodular Ternary pathMatrix)

variable {α : Type}

/-! ## Proper sums -/

/-- The cut identities viewed from the first summand. Its surviving labels
are `X`. For `D ⊆ X`, the other shore in `F` contains the whole separator `S`.
Replacing `S` by `Y` increases its rank by `rank G G.E - h`. The additive
identity keeps the equality exact in the natural numbers. -/
def SideRanks (k : ℕ) (F G M : Matroid α) : Prop :=
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  let h := rank F S
  h + 1 = k ∧ rank F X = rank F F.E ∧
    rank M M.E + h = rank F F.E + rank G G.E ∧
    ∀ D ⊆ X, rank M D = rank F D ∧
      rank M ((X \ D) ∪ Y) + h = rank F ((X \ D) ∪ S) + rank G G.E ∧
      connectivity M D = connectivity F D

/-- All binary traces occur on the separator. On the surviving labels the
two cycle spaces have the same projections and the same supported cycles.
In particular these facts apply on every other disjoint separator. -/
def SideCycles (F G M : Matroid α) : Prop :=
  let S := F.E ∩ G.E
  let X := F.E \ S
  (∀ T ⊆ S, ∃ C, IsCycle F C ∧ C ∩ S = T) ∧
    (∀ D ⊆ X, IsCycle M D ↔ IsCycle F D) ∧
    (∀ D ⊆ X, (∃ C, IsCycle M C ∧ C ∩ X = D) ↔ ∃ C, IsCycle F C ∧ C ∩ X = D)

/-- BinaryMatroids's proper binary 1-, 2- and 3-sums have separator ranks 0, 1 and 2.
Both choices of the retained summand are available for lifting cuts. -/
def ProperSumIdentities : Prop :=
  ∀ (α : Type) [Fintype α] (k : ℕ) (F G M : Matroid α), IsKSum k F G M →
    SideRanks k F G M ∧ SideRanks k G F M ∧ SideCycles F G M ∧ SideCycles G F M

/-- A connected bag is reduced when it has no two-separation of ranks at
least two on both sides. This excludes even cuts splitting a marked triangle.
In a connected bag every two-separation is exact. -/
def Reduced (M : Matroid α) : Prop :=
  KConnected 2 M ∧
    ∀ X, IsExactSeparation 2 M X → 2 ≤ rank M X → 2 ≤ rank M (M.E \ X) → False

/-- Simplicity means independence of all sets of at most two ground elements. -/
def Simple (M : Matroid α) : Prop :=
  ∀ D ⊆ M.E, D.ncard ≤ 2 → M.Indep D

/-- As in StarRefinement, retain one nonloop per parallel class in its original label.
The simplified matroid is the restriction to `S`. -/
def Representatives (M : Matroid α) (S : Set α) : Prop :=
  S ⊆ M.E ∧ (∀ j ∈ S, ¬ M.IsLoop j) ∧
    ∀ i ∈ M.E, ¬ M.IsLoop i → ∃! j, j ∈ S ∧ (i = j ∨ M.IsCircuit {i, j})

/-- Connectedness passes to both factors at orders two and three. Reducedness
passes at order three. A reduced TU bag has a connected simplification, which
is three-connected as soon as it has at least four labels. -/
def Preservation : Prop :=
  (∀ (α : Type) [Fintype α] (k : ℕ) (F G M : Matroid α), IsKSum k F G M →
    ((k = 2 ∨ k = 3) → KConnected 2 M → KConnected 2 F ∧ KConnected 2 G) ∧
    (k = 3 → Reduced M → Reduced F ∧ Reduced G)) ∧
  ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M → Reduced M →
    (∃ S, Representatives M S) ∧
    ∀ S, Representatives M S → Simple (M.restrict S) ∧ KConnected 2 (M.restrict S) ∧
      (4 ≤ S.ncard → KConnected 3 (M.restrict S))

/-- In a simple matroid the parallel-R10 alternative reduces to an R10 copy
on the entire ground. For a nonbasic simple three-connected TU matroid the
witness has λ exactly two and both shore *ranks* at least four. -/
def RankWitness : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M → Simple M → KConnected 3 M →
    ¬ Graphic M → ¬ Cographic M → ¬ Decomposition.IsR10Copy M →
    ∃ X, IsExactSeparation 3 M X ∧ 4 ≤ rank M X ∧ 4 ≤ rank M (M.E \ X)

/-! ## Signed displays in the original column order -/

open scoped Matrix

variable {r s v : ℕ}

/-- View the two returned endpoint tables as a single graph. Edge `i < r`
uses the first table at `i` and edge `r + j` uses the second at `j`. This
keeps repeated pairs separate and requires no choice of a new labelling. -/
def appendGraph (G : Digraph v r) (H : Digraph v s) : Digraph v (r + s) :=
  ⟨Fin.addCases G.tail H.tail, Fin.addCases G.head H.head⟩

/-- The complementary tableau `[-Bᵀ | I]` in primal order. The identity
columns are precisely the last `s` labels, the rows of the second test. -/
def dualTableau (B : Mat ℤ r s) : Mat ℤ s (r + s) :=
  fun i ↦ Fin.addCases ((-B.transpose) i) ((1 : Mat ℤ s s) i)

open scoped Classical in
/-- The tree occupies the basis block. Conservation gives exactly the
signed integer kernel. Every three-element circuit with all-positive
unit coordinates in that kernel is a directed triangle. -/
def GraphicDisplay (B : Mat ℤ r s) (M : Matroid (Fin (r + s)))
    (T : TreePaths.TreeEdges r) (P : TreePaths.ColumnPairs r s) : Prop :=
  let G := appendGraph T P
  G.Connected ∧ StarRefinement.Loopless G ∧ SignedSums.RepresentsAll G.incidence M ∧
    (∀ z : Fin (r + s) → ℤ, tableau B *ᵥ z = 0 ↔ G.incidence *ᵥ z = 0) ∧
    ∀ D : Set (Fin (r + s)), D.ncard = 3 → M.IsCircuit D →
      tableau B *ᵥ D.indicator (fun _ ↦ (1 : ℤ)) = 0 → StarRefinement.DirectedTriangle G D

/-- The test of `-Bᵀ` returns a tree on the primal nonbasis labels. The
chords therefore come first. All tensions are head minus tail, and the
reverse implication from the kernel to potentials requires integral values. -/
def CographicDisplay (B : Mat ℤ r s) (M : Matroid (Fin (r + s)))
    (T : TreePaths.TreeEdges s) (P : TreePaths.ColumnPairs s r) : Prop :=
  let H := appendGraph P T
  H.Connected ∧ StarRefinement.Loopless H ∧ SignedSums.RepresentsAll H.incidence M.dual ∧
    ∀ z : Fin (r + s) → ℤ, tableau B *ᵥ z = 0 ↔
      ∃ p : Fin (s + 1) → ℤ, ∀ i, z i = p (H.head i) - p (H.tail i)

/-! ## Reliance on labelled signed tree-path recognition -/

/-- The two phases, public program, bit machines and polynomial bounds are
fixed once for all dimensions and for both calls. -/
structure Recognizer where
  support : IntegerTape.Program
  signs : IntegerTape.Program
  emit : IntegerTape.Program
  binary : TreePaths.BitMachine
  check : TreePaths.BitMachine
  C : ℕ
  d : ℕ

/-- The executions from TreePaths with their public output named explicitly.
Both producers pay for the whole output, including the record on rejection.
The work bound uses one plus the number of bag labels. The bound on stored
bit lengths uses the binary input length including dimensions. -/
def Recognizer.Run (a : Recognizer) (A : Mat ℤ r s) (out : TreePaths.Output) : Prop :=
  let work := a.C * (1 + r + s) ^ a.d
  let bits := a.C * (1 + (TreePaths.inputBits A).length) ^ a.d
  ∃ t mid u halt, IntegerTape.Executes a.support (TreePaths.input A) t mid ∧
    IntegerTape.Executes a.signs mid u halt ∧ IntegerTape.Within (TreePaths.input A) (t ++ u) work bits ∧
    TreePaths.PhaseResult A a.support a.signs t u mid halt.result ∧
    out = TreePaths.publicResult halt.result t u ∧
    IntegerTape.ReturnsWithin a.emit (TreePaths.input A) work bits (· = out) ∧
    a.binary.returns (TreePaths.inputBits A) (TreePaths.outputBits out) work

/-- The body of TreePaths.Statement with the algorithm witnesses bundled in `a`.
This covers every explicit ternary matrix, including repeated or zero rows
and columns and either dimension zero. -/
def Recognizer.Spec (a : Recognizer) : Prop :=
  IntegerTape.OracleFree a.support ∧ IntegerTape.OracleFree a.signs ∧ IntegerTape.OracleFree a.emit ∧
    ∀ (r s : ℕ) (A : Mat ℤ r s), (∀ i j, Ternary (A i j)) →
      TreePaths.ChecksRecords a.check a.support a.signs A a.C a.d ∧ ∃ out, a.Run A out

/-- One call with postconditions for its two possible answers. The YES case
uses the very tree and pairs encoded by the public answer. The NO case uses
only the leading bit and soundness of rejection. -/
def Recognizer.Call (a : Recognizer) (A : Mat ℤ r s)
    (yes : TreePaths.TreeEdges r → TreePaths.ColumnPairs r s → Prop) (no : Prop) : Prop :=
  ∃ out, a.Run A out ∧
    ((∃ T P, T.Tree ∧ pathMatrix T P = A ∧ out = ([true], TreePaths.endpoints T P) ∧ yes T P) ∨
      ((∃ w, out = (false :: w, [])) ∧ ¬ TreePaths.Realizable A ∧ no))

def RelianceBridge : Prop :=
  (∃ a : Recognizer, a.Spec) ∧
  ∀ (r s : ℕ) (B : Mat ℤ r s), TotallyUnimodular (tableau B) →
      (∀ i j, Ternary (B i j)) ∧ (∀ i j, Ternary ((-B.transpose) i j)) ∧
      (Decomposition.IsNetworkMatrix B ↔ TreePaths.Realizable B) ∧
      (Decomposition.IsNetworkMatrix B.transpose ↔ TreePaths.Realizable (-B.transpose)) ∧
      ∀ M, SignedSums.RepresentsAll (tableau B) M →
        SignedSums.RepresentsAll (dualTableau B) M.dual ∧
        (Graphic M ↔ TreePaths.Realizable B) ∧ (Cographic M ↔ TreePaths.Realizable (-B.transpose)) ∧
        (KConnected 2 M → 2 ≤ r + s → ∀ a : Recognizer, a.Spec →
          a.Call B (fun T P ↦ Graphic M ∧ GraphicDisplay B M T P)
            (¬ Graphic M ∧ a.Call (-B.transpose)
              (fun T P ↦ Cographic M ∧ CographicDisplay B M T P) (¬ Cographic M)))

def Statement : Prop :=
  ProperSumIdentities ∧ Preservation ∧ RelianceBridge ∧ RankWitness

end GroupOptimization.TableauTests
