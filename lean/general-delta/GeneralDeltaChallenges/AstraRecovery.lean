import GeneralDeltaChallenges.Models
import GeneralDeltaChallenges.Paper4Recovery

/-! # Theorem A. Bounded distance and algorithmic recovery on every coordinate minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical


open Binary Saturation

/-- An intermediate bound a records the input promise of the recovery
procedure. The one constant C bounds both that promise and the error
of the full-row-rank TU output. A relabelling is allowed after the cuts. -/
def NearAt (D C : ℕ) : Prop :=
  ∃ a ≤ C, (∀ {E X : Type} [Fintype E] [Fintype X]
    (L : Submodule ℚ (E → ℚ)) (V : Submodule (ZMod 2) (X → ZMod 2)),
    Cap.rho L ≤ D → (HasMinor (modTwo L) V ∨ HasMinor (dual (modTwo L)) V) →
    regularDistance V ≤ a) ∧ RecoverRegular.TUAt a C

def NearRegular : Prop := ∀ D : ℕ, 1 ≤ D → ∃ C, NearAt D C

end GroupOptimization.GeneralDeltaIP.Astra
