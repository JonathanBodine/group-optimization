import GeneralDeltaChallenges.AstraDiskSpokes

/-! # Thickening a disk along disjoint polygonal paths (D.56) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

/-- A disk is represented by its open side. Its closed set is closure U.
The point at infinity can lie on either side. -/
def PDomain (U : Set Sphere) :=
  PTrace (frontier U) ∧ Jordan (frontier U) ∧ Region (frontier U)ᶜ U

def shade (U : Set Sphere) := (OnePoint.some : Plane → Sphere) ⁻¹' closure U
def lip (U : Set Sphere) := (OnePoint.some : Plane → Sphere) ⁻¹' frontier U

def ThickenPaths : Prop :=
  ∀ U, PDomain U → ∀ A : Set Plane, PTrace (OnePoint.some '' A) →
    shade U ∩ A ⊆ lip U →
    ∀ {I : Type} [Finite I] (P : I → Set Plane) (x y : I → Plane),
      (∀ i, PTrace (OnePoint.some '' P i) ∧
        Arc (x i) (y i) (OnePoint.some '' P i) ∧
        P i ∩ shade U = {x i} ∧ P i ∩ A = {y i}) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∀ N : Set Sphere, IsOpen N → closure U ⊆ N →
      (∀ i, OnePoint.some '' P i ⊆ N) →
      ∃ V, PDomain V ∧ closure U ⊆ closure V ∧ (∀ i, P i ⊆ shade V) ∧
        closure V ⊆ N ∧ shade V ∩ A = (shade U ∩ A) ∪ range y ∧ shade V ∩ A ⊆ lip V

end GroupOptimization.GeneralDeltaIP.Astra.Disk
