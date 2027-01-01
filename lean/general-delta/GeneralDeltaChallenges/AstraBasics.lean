import GeneralDeltaChallenges.Paper2Metric
import GeneralDeltaChallenges.Nested
import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-! # Lemmas 2.1–2.3. Distance, regularity and integral lattices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module Saturation

/-- Lemma 2.1. In addition to the linear image and intersection laws,
spell out the two coordinate operations on a smaller ground set. -/
def Distances : Prop :=
  Paper.S2.MetricLaws ∧
  ∀ {K E : Type} [Field K] [Fintype E] (U V : Submodule K (E → K)) (S : Set E),
    distance (project U S) (project V S) ≤ distance U V ∧
    distance (sectionSpace U S) (sectionSpace V S) ≤ distance U V ∧
    codimSum (project U S) (project V S) ≤ codimSum U V ∧
    codimSum (sectionSpace U S) (sectionSpace V S) ≤ codimSum U V

/-- Lemma 2.2. The last inequality is over the integers. -/
def RegularSpaces : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Submodule (ZMod 2) (E → ZMod 2)) (S : Set E),
    (Binary.Regular U → Binary.Regular (dual U) ∧ Binary.Regular (project U S) ∧
      Binary.Regular (sectionSpace U S)) ∧
    regularDistance (dual U) = regularDistance U ∧
    regularDistance (project U S) ≤ regularDistance U ∧
    regularDistance (sectionSpace U S) ≤ regularDistance U ∧
    |(regularDistance U : ℤ) - regularDistance V| ≤ (distance U V : ℤ)

/-- Lemma 2.3. Present L over ℚ by integral rows. For circuits we use
Paper II's minimal support condition in the real span of those same rows.
The nested basis theorem permits every larger saturated lattice, including
the entire ambient lattice. -/
def LatticeDuality : Prop :=
  Intersection.Nested ∧
  (∀ {E : Type} [Fintype E] {r : ℕ} {L : Submodule ℚ (E → ℚ)}
    (b : Basis (Fin r) ℤ (integralPoints L)),
    Cap.content (Matrix.of fun i j ↦ (b i).val j) = 1) ∧
  (∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    Cap.rho (dual L) = Cap.rho L ∧ modTwo (dual L) = dual (modTwo L) ∧
    ∀ {r s : ℕ} (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) E ℤ),
      Cap.Presents A L → Cap.Presents B (dual L) → ∀ e : (Fin r ⊕ Fin s) ≃ E,
      Cap.normalized A (e ∘ Sum.inl) = Cap.normalized B (e ∘ Sum.inr)) ∧
  ∀ {n r : ℕ} (A : Mat ℤ r n) (L : Submodule ℚ (Vec ℚ n)), Cap.Presents A L →
    ∀ c, GroupConstrainedIP.Circuit (Circuits.columns Aᵀ) c →
      ∀ i, (c i).natAbs ≤ Cap.rho L

end GroupOptimization.GeneralDeltaIP.Astra
