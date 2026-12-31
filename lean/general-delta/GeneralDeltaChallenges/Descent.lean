import GeneralDeltaChallenges.Regularity

/-! # The descent alternative for a rational cut

The Descent paragraph of c388fcad589b5103 uses the actual normalized cap
and the rational cut order. The two distance bounds involve saturating
each rational piece separately. No compatibility of reduction with the cut
is assumed.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

/-- Either both projections descend, both sections descend, or one shore has
full cap in both operations and the other has cap one in both operations. -/
def DescentAlternative : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
    let d := rho L
    let p := rho (project L S)
    let q := rho (project L Sᶜ)
    let s := rho (sectionSpace L S)
    let t := rho (sectionSpace L Sᶜ)
    p * t ≤ d ∧ q * s ≤ d ∧
      d₂ L ≤ d₂ (project L S) + d₂ (project L Sᶜ) + cutOrder L S ∧
      d₂ L ≤ d₂ (sectionSpace L S) + d₂ (sectionSpace L Sᶜ) + cutOrder L S ∧
      (1 < d →
        (p < d ∧ q < d) ∨ (s < d ∧ t < d) ∨
        (p = d ∧ s = d ∧ q = 1 ∧ t = 1) ∨ (q = d ∧ t = d ∧ p = 1 ∧ s = 1))

/-- Equality in the projection–section product forces exact reduction and
preserves every product of spectral values with multiplier one. -/
def TightCut : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
    rho (project L Sᶜ) * rho (sectionSpace L S) = rho L →
      project (modTwo L) Sᶜ = modTwo (project L Sᶜ) ∧
      modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ∧
      ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S),
        x * y ∈ spectrum L

end GroupOptimization.GeneralDeltaIP
