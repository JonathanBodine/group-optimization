import GeneralDeltaIP.Contract.Promise
import GeneralDeltaIP.Program.IntegralInput
import TrimodularIP.Main

/-! # The verified Δ ≤ 3 instances of the general challenge -/

namespace GroupOptimization.GeneralDeltaIP

open IP

/-- The previously verified algorithm meets the new contract after converting
the integer objective. Both polynomial bounds include this conversion. -/
theorem solvableAt_three : SolvableAt 3 :=
  Program.of_rational (P := fun I ↦ I.Promised 3)
    (Q := fun I ↦ RankMinors I.A 3) TrimodularIP.trimodular
    (fun _ h ↦ h.1) (fun _ h ↦ h.rankMinors)

/-- Includes the unimodular, bimodular and trimodular cases. -/
theorem solvableAt_of_le_three {Δ : ℕ} (hΔ : Δ ≤ 3) : SolvableAt Δ :=
  solvableAt_three.of_le hΔ

/-- It suffices to treat the bounds strictly larger than three. -/
theorem generalDelta_iff_from_four :
    GeneralDelta ↔ ∀ Δ : ℕ, 4 ≤ Δ → SolvableAt Δ := by
  refine ⟨fun h Δ hΔ ↦ h Δ (by omega),fun h Δ _ ↦ ?_⟩
  rcases Nat.lt_or_ge Δ 4 with hlt|hge
  · exact solvableAt_of_le_three (by omega)
  exact h Δ hge

end GroupOptimization.GeneralDeltaIP
