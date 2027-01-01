import GeneralDeltaChallenges.WallGraphSelect

/-!
# Lemma 3.20(1–2) — finite multigraphs, vertex width and exact-height subwalls

Edge labels need not have distinct ends. A wall of height h has h+1 rows.
The dividing test is relative to the supplied wall after deleting D.
We also require that every chosen wall lies in a single undeleted subwall.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open WallGraph

variable {E V : Type}

def separator (a b : E → V) (X : Set E) : Set V :=
  vertices a b X ∩ vertices a b Xᶜ

/-- Root a cubic leaf tree by subdividing one edge. Empty leaves permit
restriction, and can be pruned along with degree-two vertices. -/
inductive VertexLayout (a b : E → V) (w : ℕ) : Set E → Prop where
  | leaf {S : Set E} (small : S.ncard ≤ 1) (cut : (separator a b S).ncard ≤ w) :
      VertexLayout a b w S
  | fork {S T : Set E} (sep : Disjoint S T) (left : VertexLayout a b w S)
      (right : VertexLayout a b w T) (cut : (separator a b (S ∪ T)).ncard ≤ w) :
      VertexLayout a b w (S ∪ T)

/-- Branch sets of a graph minor, including the nonempty condition. -/
def CliqueModel (a b : E → V) (p : ℕ) : Prop :=
  ∃ A : Fin p → Set V, (∀ i, (A i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (∀ i, Tied a b Set.univ (A i)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, Adj a b Set.univ x y

def VertexWall : Prop :=
  ∀ h : ℕ, 2 ≤ h → Even h → ∃ w : ℕ, ∀ {E V : Type} [Fintype E] [Fintype V]
    (a b : E → V), VertexLayout a b w Set.univ ∨ Nonempty (Drawing a b Set.univ (h+1))

def FlatPacking : Prop :=
  ∀ p s h : ℕ, 2 ≤ p → 1 ≤ s → 2 ≤ h → Even h → ∃ r₀ : ℕ, ∀ r ≥ r₀,
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V),
    ¬ CliqueModel a b p → ∀ W : Drawing a b Set.univ r,
    ∃ (D : Set V) (g : ℕ) (C : Drawing a b Set.univ g)
      (R : Fin s → Drawing a b Set.univ (h+1)),
      D.ncard < Nat.choose p 2 ∧ (∃ i j, Aligned W C i j) ∧ Disjoint (Set.range C.nodes) D ∧
      Pairwise (fun i j ↦ Disjoint (yard (R i) D) (yard (R j) D)) ∧
      ∀ i, (∃ u v, Aligned W (R i) u v) ∧ Set.range (R i).nodes ⊆ Set.range C.nodes ∧
        Set.range (R i).steps ⊆ Set.range C.steps ∧
        Good W (R i) D ∧ Good C (R i) D

end GroupOptimization.GeneralDeltaIP.Paper.S3
