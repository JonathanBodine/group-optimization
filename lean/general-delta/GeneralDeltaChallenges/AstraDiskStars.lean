import GeneralDeltaChallenges.AstraDiskFaces

/-! # Incidences, adjacent sectors and faces on the sphere (D.10) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

def FaceChart : Prop :=
  ∀ A : Set Plane, PTrace (OnePoint.some '' A) →
    let P := (OnePoint.some : Plane → Sphere)
    BijOn (fun U ↦ P ⁻¹' U) {U | Region (P '' A)ᶜ U}
      {F | ∃ x ∈ Aᶜ, F = faceAt A x} ∧
    ∀ U, Region (P '' A)ᶜ U → ∀ x : Plane,
      (x : Sphere) ∈ closure U ↔ (P ⁻¹' U) ∈ sides A x

/-- Edges are arcs. Splitting at any internal point covers loops and
does not alter the sides, by the midpoint statement of D.50. -/
def DrawingSectors : Prop :=
  ∀ {E : Type} [Finite E] {a b : E → Plane} {J : E → Set Plane} {W : Set Plane},
    Drawing a b J W →
    let A := drawn J W
    (∀ e, ∀ x ∈ J e \ W, twoDirections A x) ∧
    (∀ x ∈ W, ∃ φ : {e // x ∈ J e} ≃ ↥(directions A x),
      ∀ e, directions (J e.val) x = {(φ e).val}) ∧
    ∃ L R, TwoFaces J W L R ∧
      ∀ x ∈ W, ∀ e, ∀ d ∈ directions (J e) x,
      ∀ r, radial A x r → ∀ t : ℝ, 0 < t → t < r →
      ∀ F, (F = L e ∨ F = R e) ↔
        ∃ B, sector A x r B ∧ x + t • d ∈ closure B ∧ ∃ p ∈ B, F = faceAt A p

def DrawingGeometry : Prop := LocalGeometry ∧ FaceChart ∧ DrawingSectors

end GroupOptimization.GeneralDeltaIP.Astra.Disk
