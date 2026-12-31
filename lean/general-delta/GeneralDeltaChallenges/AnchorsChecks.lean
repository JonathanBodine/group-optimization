import GeneralDeltaChallenges.AnchorsBase

/-! # Selecting checks that determine the totals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev cap (S C : Type) [Fintype S] [Fintype C] :=
  Fintype.card C * Fintype.card (Bits (Bits C) × Bits S)

def control [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (p : Bits C → I)
    (Y : I → Bits S) (y : Bits I) :=
  ((H.symm y) ∘ p,evaluate Y (H.symm y))

def works [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
    (p : Bits C → I) (Y : I → Bits S) (D : Set I) :=
  ∀ v : Bits C, control H p Y (masked D (v ∘ c)) = control H p Y (v ∘ c)

def Select : Prop :=
  ∀ {I C S : Type} [Fintype I] [Nonempty I] [Fintype C] [Fintype S]
    (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C) (Y : I → Bits S),
    ∃ (p : Bits C → I) (D : Set I), D.ncard ≤ cap S C ∧ distinguished H c p ∧
      works H c p Y D

def Respond : Prop :=
  ∀ {I C S : Type} [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
    (p : Bits C → I) (Y : I → Bits S) (D : Set I), works H c p Y D →
    ∀ v : Bits C, ∃ x, H x + (v ∘ c) = masked D (v ∘ c) ∧
      (∀ u, x (p u) = 0) ∧ evaluate Y x = 0

def Determine : Prop :=
  ∀ {I C S : Type} [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
    (p : Bits C → I) (Y : I → Bits S) (D : Set I), distinguished H c p → works H c p Y D →
    ∀ x, (∀ u, x (p u) = 0) → (∃ v : Bits C, H x = masked D (v ∘ c)) → x = 0

end GroupOptimization.GeneralDeltaIP.Anchors
