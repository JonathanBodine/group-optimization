import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffians

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

/-- Equation (I.1). For a missing label ρ and balanced columns as in Lemma I.8, the sum over χ
of the products Pf(Tχ) Pf(Πᵀ Ψχ Π) weighted by χ(−ρ) vanishes. -/
theorem fourierIdentity [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (ρ : G) (hρ : H.Missing ρ)
    (j : ℕ) (hj : j ≤ 2 * (Fintype.card G - 1)) («Π» : Matrix R (Fin (2 * j)) H.𝔽)
    (cols : H.BalancedColumns «Π») :
    ∑ χ : AddChar G ℂ, algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) * Pf («Π»ᵀ * H.Ψ χ * «Π») = 0 := by
  exact characterSumsOfPfaffians H ρ hρ j hj «Π» cols

end GroupOptimization.DeltaModularIP.Cut
end
