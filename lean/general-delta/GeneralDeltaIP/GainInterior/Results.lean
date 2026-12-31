import GeneralDeltaChallenges.GainInterior
import GeneralDeltaIP.InteriorStep.Scale

/-! # Half of a dilated box vertex on the original support

Choose a single integer multiplier for all inputs at a given tolerance.
Apply the integral box bound to the stacked equations, keeping every
coordinate that was initially zero pinned throughout.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix Finset
open scoped Classical

theorem margin_pos (d : ℕ) : 0 < margin d := by
  have pos : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  unfold margin
  positivity

theorem margin_le (d : ℕ) : margin d ≤ 1/4 := by
  have one : 1 ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  exact one_div_le_one_div_of_le (by norm_num) (show (4 : ℝ) ≤ 4*d.factorial by linarith)

theorem gainInterior : GainInterior := by
  intro d ε pos
  obtain ⟨m,big⟩ := exists_nat_gt (1 / ε)
  have hm : 0 < (m : ℝ) := lt_trans (by positivity) big
  have scale : 1 ≤ ε*m := by rw [mul_comm]; exact (div_le_iff₀ pos).mp big.le
  refine ⟨1 / (2 * (m : ℝ)),by positivity,?_⟩
  rintro N h r T W frame p x ⟨box,ht,hw⟩
  let F := univ.filter fun i ↦ x i ≠ 0
  have supp : On F x := fun i hi ↦ by simpa [F] using hi
  have gain : realMatrix W *ᵥ x = ((1 : ℕ) : ℝ) • realGain p := by simpa using hw
  obtain ⟨S,z,sub,onS,bounds,eq⟩ := interior_of_box basicBox frame.joint F x _
    supp (show 0 < m by exact_mod_cast hm) box (stacked_reading ht gain)
  refine ⟨m,z,hm,scale,?_,?_,?_⟩
  · intro i hi
    exact onS i fun mem ↦ (mem_filter.mp (sub mem)).2 hi
  · intro i
    by_cases hi : i ∈ S
    · right
      rw [show 2 * margin d = 1 / (2 * (d.factorial : ℝ)) by unfold margin; ring]
      exact bounds i hi
    exact .inl (onS i hi)
  apply split_reading
  rw [eq]
  funext i
  cases i <;> simp

end GroupOptimization.GeneralDeltaIP.Terrain
