module

public import GroupOptimization.Statements.BinaryMatroids

/-!
# TriangleSums. The R12 connectivity barrier and unsplitting virtual triangles

The twelve column labels of BinaryMatroids's binary R12 model are zero-based. Labels 0 through 5
index the identity block and labels 6 through 11 index the remaining columns in order.
The shore A12 has labels 0, 1, 4, 5, 8, 9 and B12 has labels 2, 3, 6, 7, 10, 11.
For a host matroid M, a first shore X contained in M.E specifies the ordered partition
with second shore M.E \ X.
-/

@[expose] public section

namespace GroupOptimization.TriangleSums

open BinaryMatroids

variable {α : Type}

/-- Lemma 1. Each R12 shore has rank four. Moving any one label to the opposite
shore raises the connectivity of the partition from two to three. -/
def R12Barrier : Prop :=
  ∀ R : Matroid (Fin 12), IsR12 R →
    rank R a12 = 4 ∧ rank R b12 = 4 ∧ rank R R.E = 6 ∧ connectivity R a12 = 2 ∧
    (∀ c ∈ b12, connectivity R (a12 ∪ {c}) = 3) ∧
    (∀ a ∈ a12, connectivity R (b12 ∪ {a}) = 3)

/-- The virtual separators form a pairwise disjoint family of ground subsets.
Each is a singleton or a triangle (a three-element circuit of the host). -/
def IsVirtualSeparatorFamily (M : Matroid α) (S : Set (Set α)) : Prop :=
  S.PairwiseDisjoint id ∧
    ∀ T ∈ S, T ⊆ M.E ∧ (T.ncard = 1 ∨ (T.ncard = 3 ∧ M.IsCircuit T))

/-- Every virtual triangle lies wholly on one shore of the ground partition. -/
def Unsplit (M : Matroid α) (S : Set (Set α)) (X : Set α) : Prop :=
  X ⊆ M.E ∧ ∀ T ∈ S, T.ncard = 3 → T ⊆ X ∨ T ⊆ M.E \ X

/-- The embedded labels of A12 lie on the first shore and those of B12 on the second. -/
def ExtendsR12Partition (M : Matroid α) (label : Fin 12 ↪ α) (X : Set α) : Prop :=
  label '' a12 ⊆ X ∧ label '' b12 ⊆ M.E \ X

/-- Lemma 2. A 1-separation already respects every virtual triangle. At an exact
2-separation in a 2-connected host, both shore ranks being at least two allows an
unsplit exact 2-separation with the same lower bounds. Exactness here uses BinaryMatroids's
separation convention, which also requires at least two elements on each shore.
At an exact 3-separation extending a specified labelled R12 minor partition, the
unsplit partition still extends it and has connectivity at most two. -/
def TriangleUnsplitting : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α) (S : Set (Set α)),
    Regular M → IsVirtualSeparatorFamily M S →
      (∀ X, IsSeparation 1 M X → Unsplit M S X) ∧
      (KConnected 2 M → ∀ X₀, IsExactSeparation 2 M X₀ →
        2 ≤ rank M X₀ → 2 ≤ rank M (M.E \ X₀) →
        ∃ X, Unsplit M S X ∧ IsExactSeparation 2 M X ∧
          2 ≤ rank M X ∧ 2 ≤ rank M (M.E \ X)) ∧
      (∀ (R : Matroid (Fin 12)) (label : Fin 12 ↪ α),
        IsR12 R → (R.mapEmbedding label).IsMinor M →
        ∀ X₀, IsExactSeparation 3 M X₀ → ExtendsR12Partition M label X₀ →
        ∃ X, Unsplit M S X ∧ connectivity M X ≤ 2 ∧ ExtendsR12Partition M label X ∧
          6 ≤ X.ncard ∧ 6 ≤ (M.E \ X).ncard ∧ 4 ≤ rank M X ∧ 4 ≤ rank M (M.E \ X))

/-- The labelled R12 barrier and the three unsplitting assertions for finite regular matroids. -/
def Statement : Prop := R12Barrier ∧ TriangleUnsplitting

end GroupOptimization.TriangleSums
