import GeneralDeltaChallenges.CliqueParents
import GeneralDeltaChallenges.CellRoute

/-! # Pair joins on two large shores and the resulting small cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function Clique Relations
open scoped Classical

def shore {E : Type} (S : Set E) (i : E) : Bool := decide (i ∈ S)

def PresentJoin : Prop :=
  ∀ {E : Type} [Fintype E] (J : Space E) (S : Set E), Join J S →
    ∃ (M : Type) (_ : Fintype M) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      4 ≤ Fintype.card M ∧ Clique.Independent A (shore S) ∧
      Mapping A f ∧ J = A ⊓ LinearMap.ker f

def RefineJoin : Prop :=
  ∀ {E : Type} [Fintype E] (J : Space E) (S : Set E), Join J S →
    ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : E → C)
      (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits V),
      Refines tag (shore S) ∧ J = A ⊓ LinearMap.ker f ∧ Cells A tag f

def JoinCells : Prop :=
  ∀ {E : Type} [Fintype E] (U J : Space E) (S : Set E) (g : ℕ → ℕ) (b : ℕ),
    Monotone g → Minimum.Controlled U g → distance U J ≤ b → Join J S →
    g (2+2*b) < Nat.card S → g (2+2*b) < Nat.card ↥(Sᶜ : Set E) →
      SmallCells J (g (2+2*b))

end GroupOptimization.GeneralDeltaIP.Pair
