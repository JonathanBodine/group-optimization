import GeneralDeltaChallenges.TablePool

/-! # Editing a table into a prescribed partition while retaining its identity columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

abbrev Chart (I E : Type) := Bits I →ₗ[ZMod 2] Bits E

def Masked (U : Space E) (t : E → C) :=
  ∀ c, ∀ x ∈ U, (t ⁻¹' {c}).indicator x ∈ U

def Identity (p : I → E) (f : Chart I E) := ∀ x i, f x (p i) = x i

def entry (f : Chart I E) (i : I) := f (Pi.single i 1)

def Respects (p : I → E) (t : E → C) (f : Chart I E) :=
  ∀ i e, t (p i) ≠ t e → entry f i e = 0

def loss (f g : Chart I E) := finrank (ZMod 2) (LinearMap.range (f - g))

def Inverse (W : Space E) (p : I → E) (g : Chart I E) :=
  (∀ x, g x ∈ W) ∧ ∀ y ∈ W, read (ZMod 2) p (g (read (ZMod 2) p y)) = read (ZMod 2) p y

def Section : Prop :=
  ∀ {E I C : Type} [Fintype C] (W : Space E) (p : I → E) (t : E → C),
    Masked W t → ∃ g, Inverse W p g ∧ Respects p t g

def Defect : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f g : Chart I E)
    (W : Space E), Identity p f → Inverse W p g →
    loss f g ≤ 2 * distance (LinearMap.range f) W

def Restore : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] (p : I → E) (t : E → C)
    (f g : Chart I E), Identity p f → Respects p t g →
      ∃ h, Identity p h ∧ Respects p t h ∧ loss f h ≤ loss f g

def Normalize : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (p : I → E) (t : E → C) (f : Chart I E) (W : Space E),
    Identity p f → Masked W t →
      ∃ h, Identity p h ∧ Respects p t h ∧ loss f h ≤ 2 * distance (LinearMap.range f) W

end GroupOptimization.GeneralDeltaIP.TableEdit
