import GeneralDeltaChallenges.Subdivision

/-! # Grounding via the binary kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

def BinaryZero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :=
  ∀ x : Fin m → ZMod 2, (A.map (Int.castRingHom (ZMod 2))) *ᵥ x = 0 → x = 0

def Criterion : Prop :=
  ∀ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ),
    (∀ e, Simple (A e)) → (grounded A ↔ BinaryZero A)

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
