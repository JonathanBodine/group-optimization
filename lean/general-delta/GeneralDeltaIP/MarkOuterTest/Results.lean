import GeneralDeltaIP.MarkOuterTest.Cut
import GeneralDeltaIP.MarkExits.Results
import GeneralDeltaIP.MarkRound.Results

/-! # Routing all the sample doors to the spine

If the separator were too small, a connected majority of anchors would
still meet the spine. The shore reached from the doors therefore has a
minority vote. After rounding, it still contains the entire sample and
violates the pool's protected width.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset ExitSelection Mass
open scoped Classical

theorem outerTest : OuterTest := by
  intro ι C V _ _ _ G cog e a s d Y F T A L p m l _ plentyC net anc pool exits
    sub sel size line X R drop cost start _ stop _ step
  let D := sample Y L A
  have chosen := sel.trans sub
  obtain ⟨clean,vote⟩ := sample_votes pool chosen
  have enough : 8 * ((border G D ∪ X).ncard + (side e univ D).card + 1) ≤ Fintype.card C := by
    have marks := sample_card pool chosen
    have widthD := sample_upper (A := A) (fun c hc ↦ exits.count c (sel hc))
    rw [size] at marks widthD
    have degree : d * s ≤ 3 * s := Nat.mul_le_mul_right _ (by rcases pool.degree with h|h <;> omega)
    have bound : (border G D ∪ X).ncard ≤ width G D + X.ncard := Set.ncard_union_le _ _
    have := pool.width_le
    unfold plenty at plentyC
    unfold D at bound ⊢
    omega
  obtain ⟨K,safe,joined,big⟩ := largeSet G cog e a p D (border G D ∪ X)
    net anc clean Set.subset_union_left enough
  have closed := OuterCut.closed (subset_sample Y L A) step
  have small := OuterCut.few anc clean line closed stop safe joined big
  let S := D ∪ edges G D R
  have upper : width G S ≤ width G Y + X.ncard :=
    (Set.ncard_le_ncard (OuterCut.boundary start step)).trans (Set.ncard_union_le ..)
  obtain ⟨whole,same,le,keep⟩ := roundBoundary G cog e a S net
  have minor : minority e (rounded e univ S) := by
    unfold minority
    rw [same]
    exact small
  have contain := keep D Set.subset_union_left clean
  have left : A ⊆ side e univ (rounded e univ S) := by
    apply Subset.trans _ (Selection.mono e contain)
    change A ⊆ side e univ (sample Y L A)
    rw [vote]
    exact subset_union_right
  have gain := pool.protect _ ((subset_sample Y L A).trans contain) whole minor s le_rfl
    (size.symm.trans_le (card_le_card (subset_inter chosen left)))
  exact (show X.ncard < d * s from (Nat.le_add_right ..).trans_lt cost).not_ge
    (Nat.le_of_add_le_add_left (gain.trans (le.trans upper)))

end GroupOptimization.GeneralDeltaIP.Mark
