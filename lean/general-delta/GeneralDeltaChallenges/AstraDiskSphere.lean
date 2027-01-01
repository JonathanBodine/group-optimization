import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-! # Sides of curves on the sphere (8.11 and 8.12) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := OnePoint Plane
abbrev Rim := sphere (0 : Plane) 1
abbrev UnitDisk := closedBall (0 : Plane) 1

/-- An embedded topological circle, with no assumptions on its complement. -/
def Jordan (C : Set Sphere) := Nonempty (C ≃ₜ Rim)

def Region (D U : Set Sphere) :=
  IsConnected U ∧ U ⊆ D ∧ ∀ W, IsConnected W → U ⊆ W → W ⊆ D → W = U

def Splits (D U V : Set Sphere) :=
  IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = D ∧
    Region D U ∧ Region D V ∧ ∀ W, Region D W → W = U ∨ W = V

def DiskSide (C U : Set Sphere) :=
  Region Cᶜ U ∧ frontier U = C ∧ interior (closure U) = U ∧
  ∀ e : C ≃ₜ Rim, ∃ F : closure U ≃ₜ UnitDisk,
    ∀ x : C, ∃ y : closure U, y.val = x.val ∧ (F y).val = (e x).val

def JordanSides : Prop :=
  ∀ C, Jordan C → ∃ U V, Splits Cᶜ U V ∧ DiskSide C U ∧ DiskSide C V

/-- A topological arc with prescribed endpoints. -/
def Arc (x y : Sphere) (A : Set Sphere) :=
  ∃ f : unitInterval → Sphere, Continuous f ∧ Function.Injective f ∧
    f 0 = x ∧ f 1 = y ∧ range f = A

/-- Crosscuts, also allowing nonpolygonal arcs. In the polygonal case each resulting
boundary is displayed as a union of two finite unions of segments. -/
def Crosscuts : Prop :=
  ∀ {x y : Sphere} {A B₁ B₂ U : Set Sphere}, x ≠ y →
    Arc x y A → Arc x y B₁ → Arc x y B₂ → B₁ ∩ B₂ = {x, y} →
    Region (B₁ ∪ B₂)ᶜ U → A \ {x, y} ⊆ U →
    ∃ V₁ V₂, Splits (U \ A) V₁ V₂ ∧
      Jordan (A ∪ B₁) ∧ Jordan (A ∪ B₂) ∧
      DiskSide (A ∪ B₁) V₁ ∧ DiskSide (A ∪ B₂) V₂ ∧
      closure V₁ ∪ closure V₂ = closure U ∧ closure V₁ ∩ closure V₂ = A

def JordanCrosscuts : Prop := JordanSides ∧ Crosscuts

def Annuli : Prop :=
  ∀ {C₁ C₂ U₁ U₂ : Set Sphere}, Jordan C₁ → Jordan C₂ →
    Region C₁ᶜ U₁ → Region C₂ᶜ U₂ → Disjoint (closure U₁) (closure U₂) →
    ∃ F : ↥((U₁ ∪ U₂)ᶜ : Set Sphere) ≃ₜ (↥Rim × unitInterval),
      (∀ x : ↥((U₁ ∪ U₂)ᶜ : Set Sphere), x.val ∈ C₁ ↔ (F x).2 = 0) ∧ (∀ x : ↥((U₁ ∪ U₂)ᶜ : Set Sphere), x.val ∈ C₂ ↔ (F x).2 = 1)


/-- D.54. The displayed boundary gives the polygonal case by concatenation. -/
def GlueDisks : Prop :=
  ∀ {C D U V A : Set Sphere} {x y : Sphere}, Jordan C → Jordan D →
    Region Cᶜ U → Region Dᶜ V → Arc x y A →
    closure U ∩ closure V = A → A ⊆ C ∩ D →
    let B := closure (C \ A)
    let E := closure (D \ A)
    Arc x y B ∧ Arc x y E ∧ Jordan (B ∪ E) ∧
      ∃ W, DiskSide (B ∪ E) W ∧ closure W = closure U ∪ closure V

end GroupOptimization.GeneralDeltaIP.Astra.Disk
