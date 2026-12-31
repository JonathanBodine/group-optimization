import GeneralDeltaChallenges.Patch
import GeneralDeltaIP.Waterfill.Results
import GeneralDeltaIP.LayerCake.Results

/-! # Selecting one patch test from rising heights

Allocate the heights monotonically across sheets, then select a sheet
of maximum weighted contribution. Only this sheet needs a threshold.
Every positive superlevel set on it is closed under all outgoing arcs.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

private theorem best_sheet {V : Type} [Fintype V] {l : ℕ} {h : V → ℝ}
    (c : V → ℝ) (s : V → Fin (l+1) → ℝ) (total : ∀ v, ∑ i, s v i = h v) :
    ∃ i, ∑ v, c v * h v ≤ (l + 1 : ℝ) * ∑ v, c v * s v i := by
  let f := fun i ↦ ∑ v, c v * s v i
  obtain ⟨i, _, best⟩ := univ.exists_max_image f ⟨0, mem_univ _⟩
  refine ⟨i, ?_⟩
  calc
    ∑ v, c v * h v = ∑ j, f j := by
      unfold f
      rw [sum_comm (s := univ) (t := univ) (f := fun j v ↦ c v * s v j)]
      simp_rw [← mul_sum, total]
    _ ≤ ∑ _j : Fin (l+1), f i := sum_le_sum best
    _ = _ := by simp [nsmul_eq_mul, f]

theorem patchSupport : PatchSupport := by
  intro V _ l D δ H good h rising c
  obtain ⟨_, pos, high, sheet, t, ht, _, gap, close⟩ := good
  obtain ⟨box, rise⟩ := rising
  have cover (v) : ∃ i, h v ≤ D.score v i := by
    obtain ⟨i, hi⟩ := high v
    exact ⟨i, (box v).2.trans hi⟩
  obtain ⟨s, nn, total, active, mono⟩ := waterfill h D.score δ t ht
    (by simpa using gap) (fun v ↦ (box v).1) cover
  obtain ⟨i, best⟩ := best_sheet c s total
  have le (v) : s v i ≤ h v :=
    (single_le_sum (fun j _ ↦ nn v j) (mem_univ i)).trans_eq (total v)
  obtain ⟨u, hu, score⟩ := layerCake (fun v ↦ s v i) c H pos.le
    (fun v ↦ ⟨nn v i, (le v).trans (box v).2⟩)
  let X := univ.filter fun v ↦ u ≤ s v i
  have mem (v) : v ∈ X ↔ u ≤ s v i := by simp [X]
  have live (v) (hv : v ∈ X) := rise v (hu.trans_le (((mem v).mp hv).trans (le v)))
  refine ⟨i, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun v hv ↦ sheet v i (active v i (hu.trans_le ((mem v).mp hv)))
  · exact fun v hv ↦ (live v hv).1
  · intro v hv w arc
    exact (mem w).mpr (((mem v).mp hv).trans (mono v w ((live v hv).2 w arc) (close v w arc) i))
  rw [mul_assoc]
  exact best.trans (mul_le_mul_of_nonneg_left score (by positivity))

end GroupOptimization.GeneralDeltaIP.Gain
