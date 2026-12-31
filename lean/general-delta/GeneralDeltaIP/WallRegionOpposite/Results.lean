import GeneralDeltaChallenges.WallRegionOpposite
import GeneralDeltaIP.WallRegionFactor.Results

/-! # A local physical test against constant mark readings -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations TableRegion
open scoped Classical

theorem opposite : Opposite := by
  intro F V _ _ T q S e v o faith even parts conn he _ hit
  obtain ⟨z,hz,loc,x,hx,off,test⟩ := factor T q S e v faith parts conn he hit
  obtain ⟨w,hw,same,zero⟩ := isolate T q (q e) v x faith parts hx off
  refine ⟨w,hw,?_,?_⟩
  · intro i miss
    exact zero i (fun h ↦ miss (h.symm ▸ hit)) miss
  intro y hy b physical constant root
  have left : phys F V z ⬝ᵥ phys F V y = 1 := by
    refine Eq.trans ?_ test
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = q e
    · have eq : phys F V w i = phys F V x i := same i hi
      rw [show phys F V y i = _ from physical i hi]
      by_cases mem : i ∈ S <;> simp [mem,eq]
    have vanish : phys F V z i = 0 := loc i hi
    rw [vanish,zero_mul,zero_mul]
  have right : marks F V z ⬝ᵥ marks F V y = 0 := by
    calc
      _ = ∑ j, z (.inr j) * b := by
        apply Finset.sum_congr rfl
        intro j _
        change z (.inr j) * y (.inr j) = _
        by_cases hj : z (.inr j) = 0
        · rw [hj,zero_mul,zero_mul]
        have meet : meets T q (q e) j := ⟨z,hz,loc,hj⟩
        by_cases ne : j = o
        · subst j
          rw [root meet]
        rw [constant j ne meet]
      _ = 0 := by rw [← Finset.sum_mul,even z hz,zero_mul]
  have eq := mem_dual.mp hy z hz
  rw [dotProduct,Fintype.sum_sum_type] at eq
  change phys F V z ⬝ᵥ phys F V y + marks F V z ⬝ᵥ marks F V y = 0 at eq
  rw [left,right,add_zero] at eq
  exact one_ne_zero eq

end GroupOptimization.GeneralDeltaIP.WallRegion
