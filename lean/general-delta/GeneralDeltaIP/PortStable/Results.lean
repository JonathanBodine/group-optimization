import GeneralDeltaChallenges.PortRigidity
import GeneralDeltaIP.Binary.Metric

/-! # Stability of the simultaneous kernel across a cut -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Module Binary
open scoped Classical

theorem gap_two {ι : Type} [Fintype ι] (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) :
    finrank ℚ K ≤ finrank ℚ (silent K f g) + 2 := by
  have eq := finrank_map_add_finrank_inf_ker K (f.prod g)
  have bound := (K.map (f.prod g)).finrank_le
  rw [finrank_prod,finrank_self] at bound
  rw [LinearMap.ker_prod] at eq
  unfold silent
  omega

theorem stableOf (h : OneShore) : StablePair := by
  intro ι _ K X f g linkedK tri le
  have sub : inactive K X ≤ K := fun _ hz ↦ hz.1
  by_cases full : finrank ℚ K ≤ finrank ℚ (inactive K X)
  · exact .inl (Submodule.eq_of_le_of_finrank_le sub full)
  right
  intro z hz
  by_cases small : finrank ℚ (inactive K X) ≤ finrank ℚ (silent K f g)
  · have eq := Submodule.eq_of_le_of_finrank_le le small
    rw [eq]
    exact ⟨(le hz).2,by rw [Set.indicator_indicator,Set.inter_self]; exact (le hz).2⟩
  have bound := gap_two K f g
  rcases h linkedK tri le (by omega) (by omega) with left|right
  · exact left z (le hz)
  have eq : X.indicator z = z - Xᶜ.indicator z := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]
  rw [eq]
  exact (silent K f g).sub_mem hz (right z (le hz))

end GroupOptimization.GeneralDeltaIP.PortSign
