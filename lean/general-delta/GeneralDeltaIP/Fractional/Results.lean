import GeneralDeltaIP.Fractional.Solver
import GeneralDeltaIP.Rational.Basic
import GeneralDeltaIP.Reuse.Trimodular

/-! # The fractional extension at every determinant bound

Lineality removal handles arbitrary rank. The bound-three program is
available unconditionally from the trimodular solver.
-/

namespace GroupOptimization.GeneralDeltaIP

theorem SolvableAt.fractional {Δ : ℕ} (solve : SolvableAt Δ) (hΔ : 1 ≤ Δ) :
    FractionalAt Δ :=
  (solve.rational hΔ).fractional

theorem fractionalExtension : FractionalExtension :=
  fun _ solve ↦ (solve.fractional (le_max_left ..)).mono (le_max_right ..)

theorem GeneralDelta.fractional (solve : GeneralDelta) (Δ : ℕ) : FractionalAt Δ :=
  fractionalExtension Δ (solve _ (le_max_left ..))

theorem fractionalAt_three : FractionalAt 3 :=
  RationalAt.fractional (Δ := 3) TrimodularIP.trimodular

theorem fractionalAt_of_le_three {Δ : ℕ} (hΔ : Δ ≤ 3) : FractionalAt Δ :=
  fractionalAt_three.mono hΔ

end GroupOptimization.GeneralDeltaIP
