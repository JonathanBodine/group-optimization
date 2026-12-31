import GeneralDeltaChallenges.CapPruneLine
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.Saturation.Regular

/-! # Unequal nonzero magnitudes on a rational line force cap above one -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Cap Module Saturation Binary
open scoped Classical

theorem deviation {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
    (dim : finrank ℚ L = 1) (dev : ∃ x ∈ L, Deviates x) : 1 < rho L := by
  by_contra! bound
  obtain ⟨r,A,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one (rho_le_iff.mp bound)
  have rank : r = 1 := pres.dim.symm.trans dim
  subst r
  obtain ⟨x,hx,i,j,hi,hj,ne,opp⟩ := dev
  rw [← pres.2,Cap.rowSpace,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,hc⟩ := hx
  have entry (e : E) : x e = 0 ∨ x e = c 0 ∨ x e = -c 0 := by
    have eq : x e = c 0 * (A 0 e : ℚ) := by
      rw [← hc,Fin.sum_univ_one]
      rfl
    obtain ⟨s,hs⟩ := tu.apply 0 e
    have signs : A 0 e = 0 ∨ A 0 e = 1 ∨ A 0 e = -1 := by
      rw [← hs]
      cases s <;> decide
    rcases signs with h|h|h <;> simp [eq,h]
  rcases (entry i).resolve_left hi with h|h <;>
    rcases (entry j).resolve_left hj with k|k <;> simp [h,k] at ne opp

theorem projectDeviation : ProjectDeviation := by
  intro E _ L S dim dev
  exact (deviation (project L S) dim dev).trans_le (rho_project_le L S)

end GroupOptimization.GeneralDeltaIP.CapPrune
