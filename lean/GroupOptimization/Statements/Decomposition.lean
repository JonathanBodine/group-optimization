module

public import GroupOptimization.Statements.GraphicMatroids
public import GroupOptimization.Statements.SporadicMatroids

/-!
# Decomposition. The R12 minor and Seymour's decomposition for TU matrices

The exceptional matroids use BinaryMatroids's column labels for the tableau `[I | D]`.
The matrix corollary applies to an arbitrary TU matrix, with separate
zero-based indices for its rows and columns.
-/

@[expose] public section

namespace GroupOptimization.Decomposition

open GroupOptimization.Polyhedra (Mat Digraph pathMatrix TotallyUnimodular)
open GroupOptimization.BinaryMatroids (Regular KConnected IsR10 IsR12 r10Block r10AltBlock)
open GroupOptimization.GraphicMatroids (Graphic Cographic)

/-- The images of R10's ten labels are exactly the ground elements of `M`.
The ambient type may contain further labels. -/
def IsR10Copy {α : Type} (M : Matroid α) : Prop :=
  ∃ (R : Matroid (Fin 10)) (label : Fin 10 ↪ α), IsR10 R ∧ R.mapEmbedding label = M

/-- Every 3-connected regular matroid outside the graphic, cographic and R10
cases contains an R12 minor. The twelve model labels embed into the host in
the same convention as SporadicMatroids's induced separation. The minor may be the host. -/
def R12MinorTheorem : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M → KConnected 3 M →
    ¬ Graphic M → ¬ Cographic M → ¬ IsR10Copy M →
    ∃ (R : Matroid (Fin 12)) (label : Fin 12 ↪ α),
      IsR12 R ∧ (R.mapEmbedding label).IsMinor M

variable {m n : ℕ}

/-- A row indexes an oriented tree edge, and a column indexes an arc on the
same vertices. Its entries give the signed tree path from arc tail to head. -/
def IsNetworkMatrix (A : Mat ℤ m n) : Prop :=
  ∃ (T : Digraph (m + 1) m) (G : Digraph (m + 1) n), T.Tree ∧ A = pathMatrix T G

/-- Bijections identify the input rows and columns with the five rows and five
columns of the displayed model. Each row and column has its own sign. -/
def IsSignedCopy (A : Mat ℤ m n) (D : Mat ℤ 5 5) : Prop :=
  ∃ (r : Fin m ≃ Fin 5) (c : Fin n ≃ Fin 5) (s : Fin m → ℤˣ) (t : Fin n → ℤˣ),
    ∀ i j, A i j = (s i : ℤ) * D (r i) (c j) * (t j : ℤ)

/-- Some row has at most one nonzero entry, or two distinct row labels index
linearly dependent vectors over the rationals. Transposition tests columns. -/
def HasDegenerateRow (A : Mat ℤ m n) : Prop :=
  let Q := A.map (fun z ↦ (z : ℚ))
  (∃ i, (Function.support (A i)).ncard ≤ 1) ∨
    ∃ i i' : Fin m, i ≠ i' ∧ ¬ LinearIndepOn ℚ Q.row {i, i'}

/-- Ordering the selected rows `I` and columns `J` first gives the diagonal
blocks on `I × J` and `Iᶜ × Jᶜ`. Each has both rows and columns and at least
four labels in total. The two off-diagonal blocks have rational ranks summing
to at most two. -/
def HasBlockCut (A : Mat ℤ m n) : Prop :=
  let Q := A.map (fun z ↦ (z : ℚ))
  let blockRank (rows : Finset (Fin m)) (cols : Finset (Fin n)) :=
    (Q.submatrix (fun i : rows ↦ i.val) (fun j : cols ↦ j.val)).rank
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)),
    I.Nonempty ∧ Iᶜ.Nonempty ∧ J.Nonempty ∧ Jᶜ.Nonempty ∧
    4 ≤ I.card + J.card ∧ 4 ≤ Iᶜ.card + Jᶜ.card ∧
    blockRank I Jᶜ + blockRank Iᶜ J ≤ 2

/-- Schrijver, Corollary 19.6b. Every finite TU matrix satisfies at least one
of the four alternatives on its given rows and columns. -/
def TUDecomposition : Prop :=
  ∀ (m n : ℕ) (A : Mat ℤ m n), TotallyUnimodular A →
    (IsNetworkMatrix A ∨ IsNetworkMatrix A.transpose) ∨
    (IsSignedCopy A r10Block ∨ IsSignedCopy A r10AltBlock) ∨
    (HasDegenerateRow A ∨ HasDegenerateRow A.transpose) ∨
    HasBlockCut A

/-- The R12 minor theorem and the decomposition alternatives for every TU matrix. -/
def Statement : Prop := R12MinorTheorem ∧ TUDecomposition

end GroupOptimization.Decomposition
