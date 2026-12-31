import GeneralDeltaChallenges.PartialDeviceAlign
import GeneralDeltaChallenges.QuotientPieces

/-! # A projection shielded from the exterior by a fringe -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Keeps [Fintype E] [Fintype F] (U : Space E) (Z : Space F) (i : E → F) (S : Set E) :=
  Agrees U Z (Subtype.val : ↥S → E) (i ∘ Subtype.val)

def KeepsOrder : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (Z : Space F) (i : E → F)
    (S : Set E), Injective i → Keeps U Z i S → ∀ A ⊆ S,
      cutOrder U A = cutOrder Z (i '' A)

def Size : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (V W Z : Space F) (i : E → F)
    (S : Set E) (g : ℕ → ℕ) (h k : ℕ), Injective i → Keeps U Z i S → Polarity V W →
    distance W Z ≤ h → Monotone g → Minimum.Controlled V g → ∀ A ⊆ S,
    cutOrder U A ≤ k → g (k+2*h) < Aᶜ.ncard → A.ncard ≤ g (k+2*h)

def Shield (U : Space E) (Z : Relations.Rel I E) (B : Set E) :=
  Z.map (marks I E) = U ∧
    ∀ x ∈ U, (∀ j ∈ B, x j = 0) → Sum.elim (0 : Bits I) x ∈ Z

def Shielded : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (Z : Relations.Rel I E) (B : Set E),
    Shield U Z B → ∀ S, Disjoint S B → Keeps U Z Sum.inr S

def Switch : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (V W Z : Space F) (U R : Space E)
    (i : E → F) (S : Set E) (h : ℕ),
    Polarity V W → distance W Z ≤ h → Keeps U Z i S → Polarity U R →
    ∃ W' Z' : Space F, Polarity V W' ∧ distance W' Z' ≤ h ∧ Keeps R Z' i S

def Apply : Prop :=
  ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
    (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M)
    (U R : Space E) (V W Z : Space F) (h : ℕ) (X : Set C) (i : E → F),
    QuotientDevice.Clean R t → QuotientDevice.Shows R t s f → Polarity U R →
    Polarity V W → distance W Z ≤ h → Injective i → Keeps U Z i (t ⁻¹' X) →
      ∃ (I : Type) (_ : Fintype I) (T : Relations.Rel I (s ⁻¹' X)),
        Step V T h ∧ Shares (R.map f) (s ⁻¹' X) T

end GroupOptimization.GeneralDeltaIP.PartialDevice
