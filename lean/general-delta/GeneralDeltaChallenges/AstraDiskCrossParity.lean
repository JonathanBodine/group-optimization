import GeneralDeltaChallenges.AstraDiskLocal

/-! # Crossing parity for polygonal arcs (D.12) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set

def CrossParity : Prop :=
  ∀ S : Set (Plane × Plane), S.Finite → Jordan (OnePoint.some '' carrier S) →
    ∀ U V, Splits (OnePoint.some '' carrier S)ᶜ U V →
    ∀ x y A B, SimplePolygon x y A B → GeneralPosition A B S →
      (((x : Sphere) ∈ U ↔ (y : Sphere) ∈ U) ↔ Even (A ∩ carrier S).ncard)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
