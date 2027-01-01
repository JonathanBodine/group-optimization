import GeneralDeltaIP.AstraRegular.GridDual
import GeneralDeltaIP.GridMany.Results

/-! # The finite-field grid minor theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]

theorem linkedBound [Fintype 𝕜] : LinkedBound 𝕜 :=
  linkedBound_of_obstruction noCircuitFamily

theorem gridMinor : GridMinor := by
  intro K _ _ m _
  let _ := Fintype.ofFinite K
  let n := m + 4
  obtain ⟨g,mono,pos,control⟩ := controlled (gradient K n)
  obtain ⟨b,limit⟩ := linkedBound (𝕜 := K) (n+1) g (by unfold n; omega) mono pos
  refine ⟨b+5,?_⟩
  intro E _ U wide
  suffices g : ScaledMinor U (gradient K n) from
    g.trans (ScaledMinor.of_has (gradient_minor (by unfold n; omega)))
  by_contra excluded
  obtain ⟨T,size,linked⟩ := Grid.manyTerminals U (b+4) (by omega) wide
  obtain ⟨F,iF,W,R,count,h⟩ := fewest excluded linked
  have both := bothPolarities_of_dual dualGrid n W h.omitted
  have upper := limit W R both (control W R h) h.linked
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
