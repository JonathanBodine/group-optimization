import GeneralDeltaChallenges.GridWindow

/-! # Detecting partial sums on the chosen rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

def response (x : Bits E) (S : Set E) : ZMod 2 := ∑ e ∈ S.toFinset, x e

def silent (w : E → Bits E) (W S : Set E) : Prop :=
  ∀ r ∈ W, response (w r) S = 0

def MinimalSum (w : E → Bits E) (W C : Set E) : Prop :=
  silent w W C ∧ ∀ S ⊂ C, S.Nonempty → ¬ silent w W S

def FullSums (w : E → Bits E) (W : Set E) (Q : Set (Set E)) : Prop :=
  ∀ S ⊆ ⋃₀ Q, silent w W S → ∀ C ∈ Q, S ∩ C = ∅ ∨ C ⊆ S

def ResponseLaws : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (w : E → Bits E) (S : Set E),
    (Dep U S ↔ ∀ x ∈ U, response x S = 0) ∧
    (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S))

def sumBudget (t : ℕ) := 2^(t + 2^t)

def BadLimit : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    {C ∈ Q | ¬ MinimalSum w W C}.ncard ≤ sumBudget t

def LastStrand : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    (∀ C ∈ Q, MinimalSum w W C) → FullSums w W Q

end GroupOptimization.GeneralDeltaIP.Grid
