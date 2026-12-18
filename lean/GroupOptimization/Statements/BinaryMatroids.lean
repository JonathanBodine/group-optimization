module

public import GroupOptimization.Statements.Polyhedra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# BinaryMatroids. Finite binary and regular matroids

Elements are column labels. Mathlib's `Matroid α` has a ground set `M.E : Set α`
in a common finite label type `α`. Deletion and contraction remove labels from the
ground set. When summands share a label, it denotes the identified separator element.
All row numbers and the column labels of the two exceptional models start at zero.
-/

@[expose] public section

namespace GroupOptimization.BinaryMatroids

open Matrix Set
open scoped BigOperators symmDiff

variable {α K : Type} {r : ℕ}

/-! ## Column representations -/

/-- On the specified ground set, independence is linear independence of the indexed
columns. Distinct labels with equal columns are still distinct elements. -/
def Represents [Field K] (A : Matrix (Fin r) α K) (M : Matroid α) : Prop :=
  ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn K A.col X

def Binary (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) α (ZMod 2)), Represents A M

/-- A regular matroid has an integer TU matrix representing its labelled independent
sets over the rationals. The number of rows may exceed the rank. -/
def Regular (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) α ℤ),
    Polyhedra.TotallyUnimodular A ∧ Represents (A.map (fun z ↦ (z : ℚ))) M

/-- Natural rank on finite label types, using Mathlib's rank of a restriction. -/
noncomputable def rank (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

/-- Every finite column configuration on a selected ground set determines a unique
matroid. The rank of each subset measures the dimension of its column span. -/
def ColumnMatroids (α : Type) : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (A : Matrix (Fin r) α K),
    (∀ E : Set α, ∃! M : Matroid α, M.E = E ∧ Represents A M) ∧
    ∀ (M : Matroid α), Represents A M → ∀ X ⊆ M.E,
      rank M X = Module.finrank K (Submodule.span K (A.col '' X))

/-- A TU representation gives exactly the same labelled matroid after reduction mod two. -/
def TUReduction (α : Type) : Prop :=
  ∀ (r : ℕ) (A : Matrix (Fin r) α ℤ), Polyhedra.TotallyUnimodular A → ∀ M : Matroid α,
    Represents (A.map (fun z ↦ (z : ℚ))) M ↔ Represents (A.map (fun z ↦ (z : ZMod 2))) M

/-! ## Ranks, minors and connectivity -/

/-- The two shores of the cut are `X` and `M.E \ X`, for `X ⊆ M.E`. -/
noncomputable def connectivity (M : Matroid α) (X : Set α) : ℕ :=
  rank M X + rank M (M.E \ X) - rank M M.E

/-- Seymour's k-separation has at least k elements on each shore and λ at most k-1.
The strict inequality with k excludes order zero automatically. -/
def IsSeparation (k : ℕ) (M : Matroid α) (X : Set α) : Prop :=
  X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ connectivity M X < k

def IsExactSeparation (k : ℕ) (M : Matroid α) (X : Set α) : Prop :=
  IsSeparation k M X ∧ connectivity M X + 1 = k

/-- Tutte k-connectivity excludes all separations of order below k. The lower
cardinality bounds apply to the shores of a separation. -/
def KConnected (k : ℕ) (M : Matroid α) : Prop :=
  ∀ j < k, ∀ X, ¬ IsSeparation j M X

/-- Korte–Vygen 13.10 (rank submodularity) and 13.15(b) (dual rank).
The additive dual identity avoids truncated subtraction. -/
def RankLaws (M : Matroid α) : Prop :=
  (∀ X ⊆ M.E, ∀ Y ⊆ M.E, rank M (X ∪ Y) + rank M (X ∩ Y) ≤ rank M X + rank M Y) ∧
  ∀ X ⊆ M.E, rank M.dual X + rank M M.E = X.ncard + rank M (M.E \ X)

/-- The cut value is symmetric, invariant under duality, and submodular on the ground set. -/
def ConnectivityLaws (M : Matroid α) : Prop :=
  ∀ X ⊆ M.E, connectivity M (M.E \ X) = connectivity M X ∧
    connectivity M.dual X = connectivity M X ∧ ∀ Y ⊆ M.E,
      connectivity M (X ∪ Y) + connectivity M (X ∩ Y) ≤ connectivity M X + connectivity M Y

/-- Ranks on surviving labels under deletion and contraction. A cut induces a cut
of every labelled minor by intersection with the surviving ground set. -/
def MinorLaws (M : Matroid α) : Prop :=
  (∀ D ⊆ M.E, ∀ X ⊆ M.E \ D, rank (M.delete D) X = rank M X) ∧
  (∀ C ⊆ M.E, ∀ X ⊆ M.E \ C, rank (M.contract C) X + rank M C = rank M (X ∪ C)) ∧
  ∀ N : Matroid α, N.IsMinor M → ∀ X ⊆ M.E,
    connectivity N (X ∩ N.E) ≤ connectivity M X

/-- Both representation classes pass to the complementary-base dual and to all minors. -/
def RepresentationClosure (M : Matroid α) : Prop :=
  (Binary M → Binary M.dual ∧ ∀ N : Matroid α, N.IsMinor M → Binary N) ∧
  (Regular M → Regular M.dual ∧ ∀ N : Matroid α, N.IsMinor M → Regular N)

/-! ## Binary cycles and proper sums -/

/-- A cycle is a disjoint union of circuits. The empty family gives the zero cycle. -/
def IsCycle (M : Matroid α) (C : Set α) : Prop :=
  ∃ parts : Finset (Set α),
    (∀ D ∈ parts, M.IsCircuit D) ∧ (parts : Set (Set α)).PairwiseDisjoint id ∧
    C = ⋃ D ∈ parts, D

open scoped Classical in
/-- Cycle supports in a binary representation are precisely the support sets of
kernel vectors. In characteristic two the vector on its support is identically one. -/
def BinaryCycles (α : Type) [Fintype α] : Prop :=
  ∀ (r : ℕ) (A : Matrix (Fin r) α (ZMod 2)) (M : Matroid α), Represents A M →
    ∀ C : Set α, IsCycle M C ↔ C ⊆ M.E ∧ (∑ e ∈ C.toFinset, A.col e) = 0

/-- Seymour's proper 1-, 2- and 3-sum interfaces. In a 3-sum the *whole*
common triple is a circuit in each part and contains no cocircuit of either part. -/
def ProperInterface (k : ℕ) (L R : Matroid α) : Prop :=
  let S := L.E ∩ R.E
  match k with
  | 1 => S = ∅ ∧ L.E.Nonempty ∧ R.E.Nonempty
  | 2 => 3 ≤ L.E.ncard ∧ 3 ≤ R.E.ncard ∧ ∃ e, S = {e} ∧
      ¬ L.IsLoop e ∧ ¬ L.IsColoop e ∧ ¬ R.IsLoop e ∧ ¬ R.IsColoop e
  | 3 => 7 ≤ L.E.ncard ∧ 7 ≤ R.E.ncard ∧ S.ncard = 3 ∧
      L.IsCircuit S ∧ R.IsCircuit S ∧ ∀ D ⊆ S, ¬ L.IsCocircuit D ∧ ¬ R.IsCocircuit D
  | _ => False

/-- The surviving labels form the symmetric difference of the grounds. The cycles
of the sum are exactly the symmetric differences of summand cycles with equal
traces on the common separator. -/
def IsKSum (k : ℕ) (L R M : Matroid α) : Prop :=
  let S := L.E ∩ R.E
  Binary L ∧ Binary R ∧ ProperInterface k L R ∧ Binary M ∧ M.E = L.E ∆ R.E ∧
    ∀ C : Set α, IsCycle M C ↔
      ∃ C₁ C₂, IsCycle L C₁ ∧ IsCycle R C₂ ∧ C₁ ∩ S = C₂ ∩ S ∧ C = C₁ ∆ C₂

/-- Proper binary parts have a unique labelled sum. Its two surviving parts
give an exact separation of the indicated order. -/
def ProperSums (α : Type) : Prop :=
  ∀ (k : ℕ) (L R : Matroid α),
    (Binary L → Binary R → ProperInterface k L R → ∃! M, IsKSum k L R M) ∧
    ∀ M, IsKSum k L R M → IsExactSeparation k M (L.E \ R.E)

/-! ## The two exceptional matroids -/

/-- Standard representation [I | D] with identity columns 0 to r-1 followed by
the columns of D in their original order. -/
def tableau {K : Type} [Zero K] [One K] {r n : ℕ} (D : Matrix (Fin r) (Fin n) K) :
    Matrix (Fin r) (Fin (r + n)) K :=
  fun i ↦ Fin.addCases ((1 : Matrix (Fin r) (Fin r) K) i) (D i)

/-- Schrijver §19.4 (42), first signed block, in cyclic order. -/
def r10Block : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 1, -1,  0,  0, -1;
     -1,  1, -1,  0,  0;
      0, -1,  1, -1,  0;
      0,  0, -1,  1, -1;
     -1,  0,  0, -1,  1]

/-- Schrijver §19.4 (42), second signed block with a different column basis. -/
def r10AltBlock : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 1, 1, 1;
     1, 1, 1, 0, 0;
     1, 0, 1, 1, 0;
     1, 0, 0, 1, 1;
     1, 1, 0, 0, 1]

/-- The standard R10 on labels 0 through 9, reduced from the first signed tableau. -/
def IsR10 (M : Matroid (Fin 10)) : Prop :=
  M.E = univ ∧ Represents ((tableau r10Block).map (fun z ↦ (z : ZMod 2))) M

/-- Standard binary R12. The identity has labels 0 through 5, and the six columns
of this block have labels 6 through 11 as in the labelled R12 minor of TriangleSums. -/
def r12Block : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0;
     1, 1, 0, 1, 0, 0;
     1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 1;
     0, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 1, 1]

def IsR12 (M : Matroid (Fin 12)) : Prop := M.E = univ ∧ Represents (tableau r12Block) M

/-- The specified R12 partition. Its second shore consists of labels 2, 3, 6, 7, 10, 11. -/
def a12 : Set (Fin 12) := {0, 1, 4, 5, 8, 9}
def b12 : Set (Fin 12) := a12ᶜ

/-- Both signed displays (42) are TU and yield isomorphic binary matroids. The
standard labelled models are regular and 3-connected, of ranks five and six. -/
def ExceptionalModels : Prop :=
  Polyhedra.TotallyUnimodular (tableau r10Block) ∧ Polyhedra.TotallyUnimodular (tableau r10AltBlock) ∧
  (∀ M, IsR10 M → Regular M ∧ rank M M.E = 5 ∧ KConnected 3 M ∧
    (∀ T, M.IsCircuit T → T.ncard ≠ 3) ∧
    ∃ e : Equiv.Perm (Fin 10),
      Represents ((tableau r10AltBlock).map (fun z ↦ (z : ZMod 2))) (M.mapEquiv e)) ∧
  ∀ M, IsR12 M → Regular M ∧ rank M M.E = 6 ∧ KConnected 3 M

/-- BinaryMatroids on arbitrary finite label types, including empty types and proper ground subsets. -/
def Statement : Prop :=
  (∀ (α : Type) [Fintype α], ColumnMatroids α ∧ TUReduction α ∧ BinaryCycles α ∧
    ProperSums α ∧ ∀ M : Matroid α,
      RankLaws M ∧ ConnectivityLaws M ∧ MinorLaws M ∧ RepresentationClosure M) ∧
  ExceptionalModels

end GroupOptimization.BinaryMatroids
