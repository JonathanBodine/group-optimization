import GeneralDeltaChallenges.GridPattern
import GeneralDeltaChallenges.GridTableDensity

/-! # Repeating hyperedges along independent columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {T E : Type} {l : ℕ}

def levelSet (F : Set (Set T)) (l : ℕ) := (⋃₀ F) ×ˢ (Set.univ : Set (Fin l))

/-- A basis indexed by the used row types and the successive gaps.
Each hyperedge has a reading on the prefix at each level. -/
structure Levels (U : Space E) (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E)
    (c : Set T → Fin l → E) (w : E → Bits E) : Prop where
  inj : Set.InjOn r (levelSet F l)
  basis : IsBasis U (r '' levelSet F l)
  axes : Axes U (r '' levelSet F l) w
  off : Disjoint (r '' levelSet F l) Y
  tag : ∀ a ∈ ⋃₀ F, ∀ b ∈ ⋃₀ F, ∀ i j,
    (∀ e ∈ Y, w (r (a,i)) e = w (r (b,j)) e) → a = b
  ext : ∀ D ∈ F, ∀ j, c D j ∉ r '' levelSet F l
  bit : ∀ a ∈ ⋃₀ F, ∀ i, ∀ D ∈ F, ∀ j,
    w (r (a,i)) (c D j) = if i ≤ j ∧ a ∈ D then 1 else 0

def MakeLevels : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))) (l : ℕ),
    Repeated U X Y P Q t f w z H W Z σ F → Q.ncard = l → 1 ≤ l →
    ∃ (A : Set E) (r : RowType t × Fin l → E) (c : Set (RowType t) → Fin l → E),
      Levels (center U A) Y F r c w

def EdgeSize : Prop :=
  ∀ n a : ℕ, Sparse n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
    ∀ D ∈ F, D.ncard ≤ 2*a

def adjacentTypes {T : Type} (F : Set (Set T)) (v : T) :=
  {u : T | u ≠ v ∧ ∃ D ∈ F, v ∈ D ∧ u ∈ D}

def Degree : Prop :=
  ∀ n a : ℕ, 1 ≤ a → Sparse n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 2*a+1 ≤ l →
    ∀ v, (adjacentTypes F v).ncard ≤ (2*a)^2

end GroupOptimization.GeneralDeltaIP.Grid
