import GeneralDeltaIP.GridHeight.Pin
import GeneralDeltaIP.GridLoop.Results

/-! # Point growth bounds the number of spanning layers

After normalizing the bottom rank, pin one label from the next layer.
The resulting ladder has the same bottom rank and one fewer step, but
its bottom contains at least one more point.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Mark Block Relations
open scoped Classical

namespace Height

theorem count (growth : LayerGrowth) {E : Type} [Fintype E] {n t : ℕ}
    {U : Space E} {F : ℕ → Set E} (excluded : OmitBoth n U) (lad : Ladder U F t)
    (dim : rk U (F 0) = (n+1)^2) : pts U (F 0) + t ≤ 2 ^ ((n+1)^2) := by
  induction t generalizing U F with
  | zero =>
    rw [add_zero,← dim]
    exact pts_le_pow U _
  | succ t ih =>
    have layer := lad.step 0 (Nat.succ_pos _)
    have rise : rk U (F 1) = (n+1)^2 + 1 := layer.rise.trans (by rw [dim])
    obtain ⟨e,he,more⟩ := growth n U (F 0) (F 1) excluded layer (by omega)
    have live : rk U {e} = 1 := rank_one_iff.mpr fun loop ↦
      he.2 (layer.low.contains_hull (Set.empty_subset _) loop)
    have hit : {e} ⊆ F 1 := Set.singleton_subset_iff.mpr he.1
    have rank := pinned_rank U hit
    have next : Ladder U (fun j ↦ F (1+j)) t := tail (i := 1) lad (by omega)
    have total := ih (paddedExclusion n U {e} excluded).1 (pinned next hit)
      (show rk (center U {e}) (F 1) = (n+1)^2 by omega)
    change pts (center U {e}) (F 1) + t ≤ _ at total
    omega

end Height

theorem layerBound_of_growth (h : LayerGrowth) : LayerBound := by
  intro E _ n U F t excluded lad low
  obtain ⟨D,sub,rank⟩ := Height.normalize U (F 0) low
  exact (Nat.le_add_left ..).trans (Height.count h (paddedExclusion n U D excluded).1
    (Height.pinned lad sub) rank)

theorem goodLimit_of_bound (h : LayerBound) : GoodLimit := by
  rintro E _ n U P excluded ⟨F,t,lad,start,rfl⟩
  have dim := (Height.at_index lad le_rfl).2.2
  let b := (n+1)^2
  by_cases le : b-1 ≤ t
  · have low := (Height.at_index lad le).2.2
    have limit := h n U _ _ excluded (Height.tail lad le)
      (show b ≤ rk U (F (b-1)) by omega)
    have pos : 0 < (n+1)^2 := by positivity
    unfold b at limit le
    omega
  unfold b at le
  rw [dim, start]
  exact (show 1 + t ≤ (n+1)^2 by omega).trans (Nat.le_add_right ..)

end GroupOptimization.GeneralDeltaIP.Grid
