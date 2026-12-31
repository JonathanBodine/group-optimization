import GeneralDeltaIP.CriticalStep.Projection
import GeneralDeltaIP.DirectedFeedback.Results
import GeneralDeltaIP.SheetWord.Results

/-! # A large site transversal forces a persistent center

After deleting at most t sites, fix a maximal strong live set. Sites
outside its projection admit a transversal of size b. A disjoint cycle
would give the same bound inside, while a sheet would admit a projected
directed feedback set. Excluding both cases gives the required center.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Packing
open scoped Classical

theorem criticalStep : CriticalStep := by
  intro a b t
  obtain ⟨m, clear⟩ := directedFeedback a
  refine ⟨t + (b + max b m), ?_⟩
  intro V I _ _ f R lim cheap large X hx
  let H := R \ X
  have sub : H ⊆ R := sdiff_subset
  have residual (k : ℕ) (hk : k ≤ max b m) : ¬ SiteClear f H (b+k) := by
    rintro ⟨Y, hy, hit⟩
    apply large
    refine ⟨X ∪ Y, (card_union_le _ _).trans (by omega), ?_⟩
    intro A ha cycle miss
    obtain ⟨dx, dy⟩ := disjoint_union_right.mp miss
    exact hit A (subset_sdiff.mpr ⟨ha, dx⟩) cycle dy
  have exists_block : ∃ S, Critical.Block f H S := by
    by_contra none
    apply residual b (le_max_left ..)
    refine ⟨∅, by simp, ?_⟩
    rintro _ ha ⟨A, live, rfl⟩ _
    exact none (Critical.maximal ha live)
  obtain ⟨S, block⟩ := exists_block
  have outside : SiteClear f (H \ sites S) b :=
    cheap _ (sdiff_subset.trans sub)
      ⟨_, block.sub.trans sub, ⟨S, block.live, rfl⟩, disjoint_sdiff⟩
  have bad : ¬ Sheet S := by
    intro sheet
    have hit := clear (directed f) S (sheetLimit f a lim S sheet)
    exact residual m (le_max_right ..) (block.clear outside (Critical.project hit))
  refine ⟨S, block.center bad ?_⟩
  intro A ha cycle sep
  obtain ⟨Y, hy, hit⟩ := cheap _ (block.sub.trans sub) ⟨A, ha.trans sub, cycle, sep⟩
  apply residual b (le_max_left ..)
  exact block.clear outside ⟨Y, hy, fun T ht live ↦ hit _ (sites_mono ht) ⟨T, live, rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow
