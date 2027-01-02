import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

/-- Equation (F.2) (Circuit exports). Under Definition F.2, every circuit of a site's
private kernel exports zero or a signed member of its assigned set. -/
theorem circuitExports {b : Block} (K : Configuration b) (j : Fin K.s) :
    let F := K.site j
    ∀ z, Circuit (kernel F.M) z →
      F.P *ᵥ z = 0 ∨ ∃ c ∈ F.T, F.P *ᵥ z = K.H.C.col c ∨ F.P *ᵥ z = -K.H.C.col c := by
  exact (K.site j).exports

end GroupOptimization.DeltaModularIP
end
