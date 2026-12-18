module

public import GroupOptimization.Statements.DirectedPaths

/-!
# Whole-row grids in large segmentations

All indices start at zero. In the output, row indices increase along each column and column
indices increase along each row. Thus `H₁` in the fact has index zero here. The input linkages
carry arbitrary labels, and each input row can have its own order of column blocks.
-/

@[expose] public section

namespace GroupOptimization.GridRows

open GroupOptimization.DirectedPaths

universe u

variable {α : Type u} {D : Digraph α} {p c t : ℕ}

/-- On each row, the column blocks are pairwise vertex-disjoint subpaths. The block for a
column meets that column and contains every vertex it shares with the row. -/
def IsSegmentation (P : Linkage D p) (Q : Linkage D c) : Prop :=
  ∀ i, ∃ blocks : Linkage D c, ∀ j,
    (blocks.paths j).IsSubpath (P.paths i) ∧
    (∃ v ∈ (blocks.paths j).verts, v ∈ (Q.paths j).verts) ∧
    ∀ v ∈ (P.paths i).verts, v ∈ (Q.paths j).verts → v ∈ (blocks.paths j).verts

/-- The common vertices of two paths form exactly the directed subpath `I`, contiguous in
both vertex lists. A singleton is an admissible intersection. -/
def IsIntersection (I P Q : DirPath D) : Prop :=
  I.IsSubpath P ∧ I.IsSubpath Q ∧ ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ I.verts

/-- Every position of `A` on `P` precedes every position of `B` on `P`. -/
def PrecedesOn (P A B : DirPath D) : Prop :=
  ∀ a b : Fin P.verts.length, P.verts.get a ∈ A.verts → P.verts.get b ∈ B.verts → a < b

/-- The first vertex of the original column `Q` on any selected row belongs to row `i`.
The hit may be the start of `Q`. -/
def FirstHitsRow (Q : DirPath D) (H : Linkage D t) (i : Fin t) : Prop :=
  ∃ a : Fin Q.verts.length, Q.verts.get a ∈ (H.paths i).verts ∧
    ∀ b : Fin Q.verts.length, b < a → ¬ H.UsesVertex (Q.verts.get b)

/-- A joint witness consists of ordered whole rows `H`, constructed columns `V`, their
intersection paths `I i j`, and an original column `source j` for each constructed column.
`RelMinimal` tests deletion of any row arc outside the constructed columns in the union of
these two output linkages, with the actual row start and end sets and free terminal pairing. -/
def HasWholeRowGrid [DecidableEq α] (P : Linkage D p) (Q : Linkage D c) (ht : 0 < t) : Prop :=
  ∃ H V : Linkage D t, ∃ I : Fin t → Fin t → DirPath D, ∃ source : Fin t → Fin c,
    (∀ i, ∃ k, H.paths i = P.paths k) ∧
    V.arcGraph ≤ P.arcGraph ⊔ Q.arcGraph ∧
    (∀ j, 2 ≤ (V.paths j).verts.length) ∧
    (∀ i j, IsIntersection (I i j) (H.paths i) (V.paths j)) ∧
    (∀ j i k, i < k → PrecedesOn (V.paths j) (I i j) (I k j)) ∧
    (∀ i j k, j < k → PrecedesOn (H.paths i) (I i j) (I i k)) ∧
    (∀ j, (V.paths j).start = (Q.paths (source j)).start ∧
      FirstHitsRow (Q.paths (source j)) H ⟨0, ht⟩) ∧
    RelMinimal H V.arcGraph

end GroupOptimization.GridRows
