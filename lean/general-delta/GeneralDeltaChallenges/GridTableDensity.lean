import GeneralDeltaChallenges.GridRows

/-! # Density tests by entries on a labelled basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- No zero or repeated columns in the given table. -/
def Distinct (w : E → Bits E) (B D : Set E) : Prop :=
  (∀ e ∈ D, ∃ r ∈ B, w r e ≠ 0) ∧
    ∀ e ∈ D, ∀ i ∈ D, (∀ r ∈ B, w r e = w r i) → e = i

def Sparse (n a : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), OmitBoth n U → ∀ S, pts U S ≤ a * rk U S

def LabelDensity : Prop :=
  ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (D : Set E),
    OmitBoth n U → (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
    (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) →
    D.ncard ≤ a * rk U D

def ColumnDensity : Prop :=
  ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
    (B D : Set E) (w : E → Bits E),
    OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
    D.ncard ≤ a * B.ncard

def RowDensity : Prop :=
  ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
    (B D L : Set E) (w : E → Bits E),
    OmitBoth n U → IsBasis U B → Axes U B w → D ⊆ B → Disjoint B L →
    Distinct (fun i r ↦ w r i) L D → D.ncard ≤ a * L.ncard

end GroupOptimization.GeneralDeltaIP.Grid
