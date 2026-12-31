import GeneralDeltaChallenges.GridBounds
import GeneralDeltaIP.Width.Family
import GeneralDeltaIP.Cap.Duality

/-! # Applying the grid exclusion bound in both polarities -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Cap Saturation

theorem extraction : Extraction := by
  intro h hb
  obtain ⟨D,g,hD,hg,hp,hf⟩ := branchFamily hb
  refine ⟨D,g,hD,hg,hp,?_⟩
  intro k n hn
  obtain ⟨w,hw⟩ := h D (by omega) n hn
  obtain ⟨ι,i,L,hL,hU⟩ := hf (k+w+1)
  refine ⟨ι,i,L,hL,?_⟩
  intro U hu
  obtain ⟨hd,ht,hc,hl⟩ := hU U hu
  refine ⟨by omega,ht,hc,by omega,?_⟩
  by_contra hx
  have hh : branchWidth U ≤ w := by
    rcases hu with rfl | hu
    · exact hw L hL hx
    rw [Set.mem_singleton_iff,← modTwo_dual] at hu
    rw [hu] at hx ⊢
    exact hw (dual L) (by rwa [rho_dual]) hx
  omega

end GroupOptimization.GeneralDeltaIP.Grid
