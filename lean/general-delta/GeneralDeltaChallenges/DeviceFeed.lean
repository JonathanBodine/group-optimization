import GeneralDeltaChallenges.DeviceInputs

/-! # Physical expansion and compression via exact input pin tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

/-- Supply any subspace of joint input assignments. -/
def feed (R : Relations.Rel E I) (Q : Space I) :=
  (R ⊓ Q.comap (marks E I)).map (phys E I)

/-- Ordinary untouched labels can be represented as single-bit identity
devices. No restriction is placed on the size of a physical block. -/
def Compression (U : Space E) (V : Space M) :=
  ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C)
    (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
    Inputs t u R ∧ Catalog t R s g ∧ V ≤ LinearMap.range (LinearMap.pi g) ∧
    U = feed R (V.comap (LinearMap.pi g))

def AllForms : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (t : E → C) (R : Relations.Rel E I),
      ∃ (M : Type) (_ : Fintype M) (s : M → C) (g : M → Form I), Catalog t R s g

def ExpandForms : Prop :=
  ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
    (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
    Inputs t u R → Catalog t R s g → ∀ Q : Space I,
    feed R ((Q.map (LinearMap.pi g)).comap (LinearMap.pi g)) = feed R Q ∧
    Compression (feed R Q) (Q.map (LinearMap.pi g))

def Normalize : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
    Compression U V → ∃ (C : Type) (_ : Fintype C) (t : E → C) (s : M → C)
      (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f ∧ Realizes Y f U ∧ U.map f = V

def SingleStep : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U W Z : Space E) (V : Space M) h,
    Polarity U W → distance W Z ≤ h → Compression Z V → Step U V h

def EmptyStep : Prop :=
  ∀ {E : Type} [Fintype E] (U W Z : Space E) h,
    Polarity U W → distance W Z ≤ h → Step U Z h

def Ordinary : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), Compression U U

end GroupOptimization.GeneralDeltaIP.Device
