import GeneralDeltaChallenges.BlockWidth

/-! # Expanding a layout of the marked coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def Bound (t : E → C) (b : ℕ) := ∀ i, (fiber t i).ncard ≤ b

def Follows (t : E → C) (s : M → C) (U : Space E) (V : Space M) :=
  ∀ X : Set C, cutOrder U (t ⁻¹' X) ≤ cutOrder V (s ⁻¹' X)

def Small : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (b : ℕ), S.ncard ≤ b → Layout U b S

def Bundles : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (X : Set C) (b w : ℕ),
    Bound t b → (∀ Y ⊆ X, cutOrder U (t ⁻¹' Y) ≤ w) → Layout U (b + w) (t ⁻¹' X)

def Subtree : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (V : Space M) (t : E → C) (s : M → C) (b w : ℕ),
    Bound t b → Follows t s U V → Consistent s V →
    ∀ A : Set M, Layout V w A → Layout U (b + 3*w) (t ⁻¹' Forces s V A)

def Transfer : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (V : Space M) (t : E → C) (s : M → C) (b : ℕ),
    Bound t b → Follows t s U V → Consistent s V →
      branchWidth U ≤ b + 3 * branchWidth V

end GroupOptimization.GeneralDeltaIP.BlockWidth
