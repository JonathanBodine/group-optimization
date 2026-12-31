import GeneralDeltaChallenges.SignalEnds

/-! # Sparse representatives for equality tests at the ends of a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def masked (D : Set I) (w : Bits I) := fun i ↦ if i ∈ D then w i else 0

def Sparse : Prop :=
  ∀ {I C E : Type} [Fintype I] [Fintype C] [Fintype E] [AddCommGroup E]
    (c : I → C) (f : Bits I → E), (∀ x y, f (x+y) = f x + f y) →
    ∃ D : Set I, D.ncard ≤ Fintype.card C * Fintype.card E ∧
      ∀ v : Bits C, f (masked D (v ∘ c)) = f (v ∘ c)

def distinguished (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C) (p : Bits C → I) :=
  ∀ v : Bits C, (∀ i, H.symm (v ∘ c) (p i) = 0) → v ∘ c = 0

def Tests : Prop :=
  ∀ {I C : Type} [Nonempty I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C),
    ∃ p, distinguished H c p

abbrev Colors (T : Type) := Bits T → ZMod 2

def color [Fintype T] (P : Road n S T) (i : Label n) : Colors T := fun z ↦ ends P 0 z i

def Basis : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
    ∃ (r : Fin (n+1) → Label n) (H : Bits (Fin (n+1)) ≃ₗ[ZMod 2] Bits (Fin (n+1))),
      ∀ x z i, ends P x z (r i) = H x i + color P (r i) z

end GroupOptimization.GeneralDeltaIP.Anchors
