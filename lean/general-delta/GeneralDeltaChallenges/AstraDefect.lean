import GeneralDeltaChallenges.Paper4Pruning

/-! # Lemmas 10.1 and 10.4. The defect and its behavior under a split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Cap Saturation

def defect {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
    (V : Submodule (ZMod 2) (E → ZMod 2)) :=
  codimSum (modTwo L) V + 2 * Nat.log 2 (rho L)

def SplitDistance : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U V : Submodule K (E → K))
    (X : Set E) [Fintype X] [Fintype ↥(Xᶜ : Set E)],
    codimSum (project U X) (project V X) +
    codimSum (sectionSpace U Xᶜ) (sectionSpace V Xᶜ) ≤ codimSum U V

def SplitDefect : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
    (V : Submodule (ZMod 2) (E → ZMod 2))
    (X : Set E) [Fintype X] [Fintype ↥(Xᶜ : Set E)],
    defect (project L X) (project V X) +
    defect (sectionSpace L Xᶜ) (sectionSpace V Xᶜ) ≤ defect L V

end GroupOptimization.GeneralDeltaIP.Astra.Approx
