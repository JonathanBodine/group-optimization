import GeneralDeltaChallenges.Saturation
import GeneralDeltaChallenges.Cap
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Nested bases of saturated lattices

The lattice step of the intersection estimate in 4970cce357ec2835(2).
The prescribed basis is retained exactly on the first summand. Any
basis of the lattice realizes the cap among its full minors.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Module Saturation

def Nested : Prop :=
  (∀ {ι : Type} [Fintype ι] {L X : Submodule ℚ (ι → ℚ)} {k : ℕ}, L ≤ X →
    ∀ b : Basis (Fin k) ℤ (integralPoints L),
    ∃ a : ℕ, k + a = finrank ℚ X ∧
      ∃ B : Basis (Fin k ⊕ Fin a) ℤ (integralPoints X),
        ∀ i, (B (.inl i) : ι → ℤ) = (b i : ι → ℤ)) ∧
  (∀ {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] {L : Submodule ℚ (ι → ℚ)}
    (b : Basis J ℤ (integralPoints L)),
    (∀ I : J → ι, (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs ≤ Cap.rho L) ∧
    ∃ I : J → ι, (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs = Cap.rho L)

end GroupOptimization.GeneralDeltaIP.Intersection
