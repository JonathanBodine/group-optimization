import GeneralDeltaChallenges.DeviceSplit

/-! # Input forms exposed by pins in an arbitrary binary relation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

abbrev Form (I : Type) := Bits I →ₗ[ZMod 2] ZMod 2

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

def fiberZero (R : Relations.Rel E I) := (R ⊓ LinearMap.ker (marks E I)).map (phys E I)

def Detected (R : Relations.Rel E I) (B : Set E) (a : Form I) :=
  a ≠ 0 ∧ ∃ P ⊆ B, attainable R P = LinearMap.ker a

def Gives [Fintype E] (R : Relations.Rel E I) (x : Bits E) (a : Form I) :=
  ∀ v ∈ R, x ⬝ᵥ phys E I v = a (marks E I v)

def Detection : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I), R.map (marks E I) = ⊤ →
    ∀ (B : Set E) (a : Form I), a ≠ 0 →
      (Detected R B a ↔ ∃ x, Pair.Elementary (dual (fiberZero R)) x ∧
        support x ⊆ B ∧ Gives R x a)

def GivesForm : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I), R.map (marks E I) = ⊤ →
    ∀ x ∈ dual (fiberZero R), ∃ a, Gives R x a

structure Inputs (t : E → C) (u : I → C) (R : Relations.Rel E I) : Prop where
  blocks : Clique.Independent R (Sum.elim t u)
  full : R.map (marks E I) = ⊤
  two : ∀ i, (u ⁻¹' {i}).ncard ≤ 2

structure Catalog (t : E → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I) : Prop where
  exactList : ∀ i a, Detected R (t ⁻¹' {i}) a ↔ ∃ j, s j = i ∧ g j = a
  distinct : ∀ j k, s j = s k → g j = g k → j = k

def LocalForm : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (t : E → C) (u : I → C) (R : Relations.Rel E I), Inputs t u R →
    ∀ i a, Detected R (t ⁻¹' {i}) a → ∀ z : Bits I, a ((u ⁻¹' {i}).indicator z) = a z

def InputShape : Prop :=
  ∀ {I M C : Type} [Fintype I] [Fintype M] [Fintype C]
    (u : I → C) (s : M → C) (g : M → Form I), (∀ i, (u ⁻¹' {i}).ncard ≤ 2) →
    (∀ j, g j ≠ 0) → (∀ j k, s j = s k → g j = g k → j = k) →
    (∀ j z, g j ((u ⁻¹' {s j}).indicator z) = g j z) →
    ∀ i, Shape (LinearMap.range (LinearMap.pi g)) (s ⁻¹' {i}) ∨ (s ⁻¹' {i}).ncard = 2

def RecordForms : Prop :=
  ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
    (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
    Inputs t u R → Catalog t R s g →
    ∃ f : Bits E →ₗ[ZMod 2] Bits M,
      (∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) ∧
      R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R

def InputList : Prop :=
  ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
    (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
    Inputs t u R → Catalog t R s g →
    ∃ f : Bits E →ₗ[ZMod 2] Bits M, Listed t s (R.map (phys E I)) f ∧
      (∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) ∧
      R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R

end GroupOptimization.GeneralDeltaIP.Device
