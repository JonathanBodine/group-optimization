import GeneralDeltaChallenges.PartialDevice
import GeneralDeltaChallenges.DeviceSteps

/-! # Comparing the projection and supported section on retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Agrees {A : Type} [Fintype E] [Fintype F] (U : Space E) (Z : Space F)
    (i : A → E) (j : A → F) :=
  copies U i = copies Z j ∧ copies (dual U) i = copies (dual Z) j

def Shares (U : Space E) (S : Set E) (Z : Relations.Rel I S) :=
  Z.map (marks I S) = project U S ∧
    ∀ x : Bits S, Sum.elim (0 : Bits I) x ∈ Z ↔ embed S x ∈ U

def Align : Prop :=
  ∀ {E I F : Type} [Fintype E] [Fintype I] [Fintype F]
    (U : Space E) (S : Set E) (Z : Space F) (j : S → F) (e : I ⊕ ↥S ≃ F),
    (∀ x, e (.inr x) = j x) →
      (Shares U S (copies Z e) ↔ Agrees U Z (Subtype.val : S → E) j)

def MoveStep : Prop :=
  ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (U W Z : Space F) (h : ℕ) (e : E ≃ F), Frame t s Y f → Polarity U W →
      distance W Z ≤ h → Realizes Y f (copies Z e) → Step U ((copies Z e).map f) h

def Preserve : Prop :=
  ∀ {E M C I : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype I]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (U : Space E), Frame t s Y f → Realizes Y f U →
    ∀ (X : Set C) (Z : Relations.Rel I (t ⁻¹' X)), Shares U (t ⁻¹' X) Z →
      Realizes (directSum ⊤ (project Y (t ⁻¹' X))) (plus I (narrow t s X f)) Z ∧
        Shares (U.map f) (s ⁻¹' X) (Z.map (plus I (narrow t s X f)))

def Compress : Prop :=
  ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (U : Space E) (V W Z : Space F) (h : ℕ) (X : Set C) (j : ↥(t ⁻¹' X) → F),
    Frame t s Y f → Realizes Y f U → Polarity V W → distance W Z ≤ h →
    Injective j → Agrees U Z Subtype.val j →
      ∃ (I : Type) (_ : Fintype I) (e : I ⊕ ↥(t ⁻¹' X) ≃ F) (R : Relations.Rel I (s ⁻¹' X)),
        (∀ x, e (.inr x) = j x) ∧ R = (copies Z e).map (plus I (narrow t s X f)) ∧
        Step V R h ∧ Shares (U.map f) (s ⁻¹' X) R

end GroupOptimization.GeneralDeltaIP.PartialDevice
