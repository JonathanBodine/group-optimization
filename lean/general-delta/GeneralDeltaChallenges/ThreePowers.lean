import GeneralDeltaChallenges.ThreeRead

/-! # Primitive minors of signed incidence matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

def dyadic {E : Type} [Fintype E] (U : Submodule ℚ (E → ℚ)) :=
  ∀ d ∈ Cap.spectrum U, ∃ m : ℕ, d = 2^m

def SignedDet : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ),
    (∀ i, Gain.Reading.Simple (A i)) → A.det ≠ 0 →
    A.det.natAbs = 2 ^ (m - (A.map (Int.castRingHom (ZMod 2))).rank)

def Powers : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ),
    (∀ i, Gain.Reading.Simple (A i)) → Gain.Reading.grounded A →
      LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col ∧ dyadic (readings ℚ A)

end GroupOptimization.GeneralDeltaIP.ThreeRead
