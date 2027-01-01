import GeneralDeltaChallenges.FlagLipschitz
import GeneralDeltaChallenges.Paper3Valuation
import GeneralDeltaChallenges.Spectral

/-! # Proposition 2.3, parts (1)–(3) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Binary Cap Saturation Module

/-- The two metric assertions hold over an arbitrary field. -/
def MetricLaws : Prop :=
  ∀ {K E F : Type} [Field K] [Fintype E] [Fintype F]
    (U V W : Submodule K (E → K)) (R S : Submodule K (F → K))
    (g : (E → K) →ₗ[K] (F → K)),
    distance U W ≤ distance U V + distance V W ∧
    codimSum U W ≤ codimSum U V + codimSum V W ∧
    distance (dual U) (dual V) = distance U V ∧
    codimSum (dual U) (dual V) = codimSum U V ∧
    distance (directSum U R) (directSum V S) ≤ distance U V + distance R S ∧
    codimSum (directSum U R) (directSum V S) = codimSum U V + codimSum R S ∧
    distance (U.map g) (V.map g) ≤ distance U V ∧
    codimSum (U.map g) (V.map g) ≤ codimSum U V ∧
    distance (U ⊓ W) (V ⊓ W) ≤ distance U V ∧
    codimSum (U ⊓ W) (V ⊓ W) ≤ codimSum U V

def FlagStability : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Submodule (ZMod 2) (E → ZMod 2)),
    regularDistance (dual U) = regularDistance U ∧
    Flag.nonregularity (dual U) = Flag.nonregularity U ∧
    |(Flag.nonregularity U : ℤ) - Flag.nonregularity V| ≤ (codimSum U V : ℤ) ∧
    codimSum U V ≤ 2 * distance U V

def SaturatedDuality : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    (∀ {r : ℕ} (H : Matrix (Fin r) E ℤ), Presents H L →
      rho L = Finset.univ.sup (magnitude H) / content H) ∧
    finrank (ZMod 2) (modTwo L) = finrank ℚ L ∧
    modTwo (dual L) = dual (modTwo L) ∧ rho (dual L) = rho L ∧
    (rho L = 1 ↔ HasTUBasis L)

def MetricAndValuation : Prop :=
  MetricLaws ∧ FlagStability ∧ SaturatedDuality ∧ S3.ValuationLaws ∧ S3.ValuationDrop

end GroupOptimization.GeneralDeltaIP.Paper.S2
