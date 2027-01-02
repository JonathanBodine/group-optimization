import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.VariationIdentity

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
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

/-- Equation (I.3). With the standing graph and the two derivative
factorizations of Lemma I.19, the projected wedges agree modulo im Y. -/
theorem variationWedges [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
    (d : H.Variation ψ K) :
    let P := overField K H.P
    let Q := overField K (H.Q ψ ω)
    Congruent (overField K (H.Y ψ ω))
      (wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂)) (wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂')) := by
  exact (variationIdentity H q hq hG ρ hρ ψ hψ ω hY).1 K d

end GroupOptimization.DeltaModularIP.Cut
end
