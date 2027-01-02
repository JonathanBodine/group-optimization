import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.ReadingInPotentialsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Equation (D.2) (Reading in potentials). In the setting of forbidden systems the
reading at a level is its fixed form plus the jump evaluated on the potentials. -/
theorem readingInPotentials {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (_hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (p : BottomEnds R₀ T) (ξ : Increments m R₀)
    (z : T → ZMod 2) (c : C₀) (l : Fin (m + 1)) :
    let Q := P.restrict R₀ C₀
    ρ Q ξ z c l = ϑ Q p (totals ξ) z c + ∑ i, Q.jump i c * φ p ξ z l i := by
  exact forbiddenSystems_aux_read _ p ξ z c l

end GroupOptimization.DeltaModularIP
end
