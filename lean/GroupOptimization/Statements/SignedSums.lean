module

public import GroupOptimization.Statements.IntegerTape
public import GroupOptimization.Statements.BinaryMatroids

/-!
# SignedSums. Signed TU factorization at a supplied separation

Rows and original columns are numbered from zero. The supplied mask selects the shore
`X : Finset (Fin m)`, and its complement selects `Y`. The two factors keep those original
column labels. Both append the same fresh singleton or the same ordered triple of fresh labels.
-/

@[expose] public section

namespace GroupOptimization.SignedSums

open Matrix

variable {m r s : ℕ}

/-- The one-by-one minors of a TU integer matrix in particular give ternary entries.
Full row rank is measured over the rationals. -/
def FullRowRankTU {J : Type} [Fintype J] (A : Matrix (Fin r) J ℤ) : Prop :=
  Polyhedra.TotallyUnimodular A ∧ (A.map (fun z ↦ (z : ℚ))).rank = r

/-- All column labels, including loops and parallel copies, belong to the ground. -/
def RepresentsAll {J : Type} (A : Matrix (Fin r) J ℤ) (M : Matroid J) : Prop :=
  M.E = Set.univ ∧ BinaryMatroids.Represents (A.map (fun z ↦ (z : ℚ))) M

/-- The supplied two-separation may split virtual triangles. -/
def TwoSeparation (M : Matroid (Fin m)) (X : Set (Fin m)) : Prop :=
  BinaryMatroids.IsExactSeparation 2 M X ∧ 2 ≤ BinaryMatroids.rank M X ∧ 2 ≤ BinaryMatroids.rank M (M.E \ X)

/-- The existing virtual separators are pairwise disjoint singletons or matroid triangles. -/
def VirtualSeparators (M : Matroid (Fin m)) (S : Set (Set (Fin m))) : Prop :=
  S.PairwiseDisjoint id ∧
    ∀ T ∈ S, T ⊆ M.E ∧ (T.ncard = 1 ∨ (T.ncard = 3 ∧ M.IsCircuit T))

/-- Every existing virtual triangle lies wholly on one shore of this cut. -/
def Unsplit (M : Matroid (Fin m)) (S : Set (Set (Fin m))) (X : Set (Fin m)) : Prop :=
  X ⊆ M.E ∧ ∀ T ∈ S, T.ncard = 3 → T ⊆ X ∨ T ⊆ M.E \ X

/-- Reducedness excludes every unsplit two-separation with both ranks at least two.
The exclusion and the supplied three-separation refer to the same virtual family. -/
def ThreeSeparation (M : Matroid (Fin m)) (S : Set (Set (Fin m))) (X : Set (Fin m)) : Prop :=
  BinaryMatroids.KConnected 2 M ∧ (∀ Z, TwoSeparation M Z → ¬ Unsplit M S Z) ∧
    Unsplit M S X ∧ BinaryMatroids.IsExactSeparation 3 M X ∧
    4 ≤ X.ncard ∧ 4 ≤ (M.E \ X).ncard ∧ 3 ≤ BinaryMatroids.rank M X ∧ 3 ≤ BinaryMatroids.rank M (M.E \ X)

/-- The old columns are exactly the elements of this shore. Fresh columns have ordered
IDs in `Fin s`, with `s = 1` for a two-sum and `s = 3` for a three-sum. -/
structure Factor (X : Finset (Fin m)) (s : ℕ) where
  rows : ℕ
  matrix : Matrix (Fin rows) (↥X ⊕ Fin s) ℤ

/-- In the common label type, an old column keeps its original ID and fresh column `j`
has the same label `Sum.inr j` in both factors. -/
def factorLabels (X : Finset (Fin m)) : (↥X ⊕ Fin s) ↪ (Fin m ⊕ Fin s) :=
  (Function.Embedding.subtype (· ∈ X)).sumMap (Function.Embedding.refl _)

/-- The represented matroids form the proper binary sum on the original labels.
`BinaryMatroids.IsKSum` includes both interface admissibility and equality of labelled cycle spaces. -/
def LabelledSum (k : ℕ) (M : Matroid (Fin m)) {X : Finset (Fin m)}
    (L : Factor X s) (R : Factor Xᶜ s) : Prop :=
  ∃ ML MR, RepresentsAll L.matrix ML ∧ RepresentsAll R.matrix MR ∧
    BinaryMatroids.IsKSum k (ML.mapEmbedding (factorLabels X)) (MR.mapEmbedding (factorLabels Xᶜ))
      (M.mapEmbedding Function.Embedding.inl)

/-- The boundary of the ordered triple in zero-based coordinates. -/
def tracePartial (t : Fin 3 → ℤ) : Fin 3 → ℤ := ![t 2 - t 0, t 0 - t 1, t 1 - t 2]

/-- Zero on the old columns and +1 on each of the three shared columns is a signed circuit. -/
def PositiveTriangle {X : Finset (Fin m)} (F : Factor X 3) : Prop :=
  Polyhedra.ElementaryCircuit F.matrix (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))

/-- For every original integer vector, the factor vectors restrict to its two shores.
Only their fresh coordinates `a,b` are existentially chosen, subject to `compatible`. -/
def KernelGluing (A : Matrix (Fin r) (Fin m) ℤ) {X : Finset (Fin m)}
    (L : Factor X s) (R : Factor Xᶜ s) (compatible : (Fin s → ℤ) → (Fin s → ℤ) → Prop) : Prop :=
  ∀ z : Fin m → ℤ, A *ᵥ z = 0 ↔ ∃ a b : Fin s → ℤ,
    L.matrix *ᵥ Sum.elim (fun j ↦ z j.val) a = 0 ∧
    R.matrix *ᵥ Sum.elim (fun j ↦ z j.val) b = 0 ∧ compatible a b

/-- Unary row and column counts, row-major signed matrix, and 0/1 shore mask in column
order (1 for X). The matroid and the virtual family serve as mathematical promises. -/
def input (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) : IntegerTape.Store :=
  IntegerTape.initial [r, m] [RationalSolve.rowMajor (A.map (fun z ↦ (z : ℚ))),
    List.ofFn (fun e : Fin m ↦ if e ∈ X then 1 else 0)]

/-- Field operations, numerical comparisons and integer divmod each cost one arithmetic
operation. All events, including tape movement and bit bookkeeping, count in `IntegerTape.Within`. -/
def isArithmetic : IntegerTape.Event → Bool
  | .base (.field ..) | .base (.comparison _) | .divmod .. => true
  | _ => false

end GroupOptimization.SignedSums
