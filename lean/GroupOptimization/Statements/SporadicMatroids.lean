module

public import GroupOptimization.Statements.Splitter

/-!
# SporadicMatroids. The R10 splitter and the separation induced by R12

The exceptional models use BinaryMatroids's zero-based column labels for `[I | D]`: the first five
columns of R10 and the first six of R12 are basis elements. An embedding `label` renames
all model elements into the host's finite label type `α`. Its range is the ground of the
copy, not necessarily the whole ground of the host or the whole type `α`.
-/

@[expose] public section

namespace GroupOptimization.SporadicMatroids

open GroupOptimization.BinaryMatroids GroupOptimization.Splitter

/-- Deleting or contracting one element of a 3-connected regular matroid cannot give
R10. More generally, each labelled R10 is a splitter for the class of regular matroids:
no 3-connected member has a proper minor isomorphic to it. -/
def R10Splitter : Prop :=
  ∀ (α : Type) [Fintype α] (R : Matroid (Fin 10)) (label : Fin 10 ↪ α), IsR10 R →
    let N := R.mapEmbedding label
    (∀ H : Matroid α, Regular H → SingleStep N H → ¬ KConnected 3 H) ∧
      IsSplitter {H | Regular H} N

/-- Every R12 minor of a 3-connected regular host induces an exact 3-separation with
at least four elements on each shore. The first shore restricts to the images of labels
`0, 1, 4, 5, 8, 9` (`a12`); the opposite shore therefore contains the other six minor
labels. The minor need not be proper, so the claim includes R12 itself. -/
def R12InducedSeparation : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α) (R : Matroid (Fin 12)) (label : Fin 12 ↪ α),
    Regular M → KConnected 3 M → IsR12 R → (R.mapEmbedding label).IsMinor M →
    ∃ X : Set α, IsExactSeparation 3 M X ∧ 4 ≤ X.ncard ∧ 4 ≤ (M.E \ X).ncard ∧
      X ∩ (R.mapEmbedding label).E = label '' a12

/-- The R10 splitter and induced R12 separation assertions for finite regular matroids. -/
def Statement : Prop := R10Splitter ∧ R12InducedSeparation

end GroupOptimization.SporadicMatroids
