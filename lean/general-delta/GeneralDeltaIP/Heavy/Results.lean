import GeneralDeltaIP.Heavy.Hitting
import GeneralDeltaIP.WallRings.Results
import GroupOptimization.Elementary.Unrooted

/-! # Fractional packing of directed cycles using the earlier wall theorem -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset BrambleWall

theorem directedPacking : DirectedPacking := by
  intro k
  obtain ⟨h,_,_,wall⟩ := Elementary.unrooted.{0}
  obtain ⟨b,hb,bound⟩ := bounded_by_hitting (Elementary.tower h (k+2)) k
  refine ⟨b,hb,?_⟩
  intro V _ _ D lim ι _ f w live nn load
  have prev := bound D (by
    intro B bramble hit
    obtain ⟨W⟩ := wall (k+2) (by omega) V D B bramble hit
    obtain ⟨g,hg,disj⟩ := wallRings (by omega) W
    have := lim _ g hg disj
    omega)
  choose g sub hg strong using fun i ↦ strong_core (live i)
  apply prev _ lim g w hg strong nn
  intro v
  refine (sum_le_sum (fun i _ ↦ ?_)).trans (load v)
  by_cases hi : v ∈ g i
  · simp [hi,sub i hi]
  simp only [ite_eq_right hi]
  split
  · exact nn i
  exact le_rfl

end GroupOptimization.GeneralDeltaIP.Packing
