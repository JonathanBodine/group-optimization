import GeneralDeltaChallenges.JoinReward
import GeneralDeltaIP.DifferenceBlocks.Results
import GeneralDeltaIP.RemovalSum.Results
import GeneralDeltaIP.ScaleHit.Results

/-! # Applying the deletion estimate before returning to the original lattice -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

theorem joinReward : JoinReward := by
  intro V I J _ _ L F M b B S Z X t a A reward cap base price keep offers apart
  let R := fun i ↦ (t i).cut A
  have cuts : ∀ i ∈ X, B \ R i ∈ delete L Z ∧ M - F (B \ R i) ≤ a i := by
    intro i hi
    obtain ⟨leg, bound⟩ := offers i hi A
    exact ⟨leg, by dsimp [R]; linarith⟩
  obtain ⟨legal, cost⟩ := removalUnion X R a (reward.restrict Z) cap base cuts
  have clean : ∀ x ∈ S, x ∉ X.biUnion R := by
    intro x hx mem
    obtain ⟨i, hi, part⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (apart i hi) ((t i).cut_sub A part) hx
  have meet : (B \ X.biUnion R) ∩ S = B ∩ S := by
    ext x
    have := clean x
    simp only [mem_inter, mem_sdiff]
    tauto
  have join : (B ∪ S) \ X.biUnion R = (B \ X.biUnion R) ∪ S := by
    ext x
    have := clean x
    simp only [mem_union, mem_sdiff]
    tauto
  have old := (mem_delete.mp legal).1
  have gain := reward.sup old keep
  rw [meet] at gain
  change (B ∪ S) \ X.biUnion R ∈ L ∧
    F S + (M - F (B ∩ S)) - (b + ∑ i ∈ X, a i) ≤ F ((B ∪ S) \ X.biUnion R)
  rw [join]
  exact ⟨reward.union old keep, by linarith only [price, cost, gain]⟩

end GroupOptimization.GeneralDeltaIP.PolyHit
