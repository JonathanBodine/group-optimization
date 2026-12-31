import GeneralDeltaChallenges.GridCells

/-! # Selecting cells on both sides of a complete bipartite graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def nonincident (L : Set E × Set E → Set E) (P : Set (Set E)) (C : Set E) :=
  used L (P \ {C})

def VisiblePairs (M : E → Set E) (L : Set E × Set E → Set E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → ∃ e ∈ L (C,D),
    Visible M (nonincident L P C) C e ∧ Visible M (nonincident L P D) D e

def MasksSmall : Prop :=
  ∀ n a c m : ℕ, Sparse n a → ∃ k : ℕ, ∀ {E : Type} [Fintype E] (U : Space E)
    (P : Set (Set E)) (L : Set E × Set E → Set E) (M : E → Set E),
    OmitBoth n U → Direct U P → Assigned U (⋃₀ P) (tests P) L c →
    Describes U (⋃₀ P) (used L P) M → k ≤ P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ FewCells M L Q a

def SeeBoth : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P Q : Set (Set E)) (L : Set E × Set E → Set E)
    (M : E → Set E) (a c : ℕ),
    Assigned U (⋃₀ P) (tests P) L c → Describes U (⋃₀ P) (used L P) M →
    Q ⊆ P → FewCells M L Q a → 2 * 2^a < c → VisiblePairs M L Q

def Rectangle : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {T : Type} [Fintype T] (P : Set T) (color : T → T → Fin a),
      m ≤ P.ncard → ∃ A ⊆ P, ∃ B ⊆ P, Disjoint A B ∧ A.ncard = l ∧ B.ncard = r ∧
        ∃ i, ∀ x ∈ A, ∀ y ∈ B, color x y = i

structure CellChoice (M : E → Set E) (I : Set E) (P A B : Set (Set E)) (W : Set E → Set E) :
    Prop where
  sub : A ∪ B ⊆ P
  sep : Disjoint A B
  cells : ∀ C ∈ A ∪ B, W C ⊆ C ∧ (W C).Nonempty
  edges : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∈ I, varies M (W C) e ∧ varies M (W D) e ∧
    ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e

def PickCells : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {E : Type} [Fintype E] (Q : Set (Set E)) (M : E → Set E)
      (L : Set E × Set E → Set E),
      m ≤ Q.ncard → FewCells M L Q a → VisiblePairs M L Q →
      ∃ (A B : Set (Set E)), ∃ W, A.ncard = l ∧ B.ncard = r ∧ CellChoice M (used L Q) Q A B W

end GroupOptimization.GeneralDeltaIP.Grid
