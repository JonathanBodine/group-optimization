import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.BoundedSiteCount
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PairingReadings

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Apply the reading matching to the opposite terminals. Counting the distinct
pair sums instead of taking a basis gives a coarser uniform codimension bound. -/
theorem UniqueMinor.siteBound (h : ℕ) (hh : 1 ≤ h) :
    ∃ r : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : PathData n S T),
      AdmissiblePath h P → n ≤ r := by
  obtain ⟨k,pairs⟩ := pairingReadings h hh
  let a := max (k+4) (2^k * 2)
  obtain ⟨r,small⟩ := boundedSiteCount a h
  refine ⟨max r 2,?_⟩
  intro n S T _ _ P good
  by_cases hn : 3 ≤ n
  · apply le_trans _ (le_max_left ..)
    obtain _|d := n
    · omega
    obtain ⟨ι,perfect,rank,few⟩ := pairs P hn good
    let M : Shared.Mates.Matching d := ⟨ι,perfect.1,perfect.2⟩
    let N := Shared.PairDual.opposite M
    refine small P N.mate good ⟨N.twice,N.diff⟩ ?_ ?_
    · obtain ⟨Q,path,_,base,jump⟩ := numberedPath P good
      rw [discrepancyCount P N Q base]
      apply (Shared.PairDual.discrepancyBound Q M path).trans
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ (le_max_right ..)
      apply Nat.mul_le_mul_right
      rw [← readingDifferences P M Q base jump]
      let V := Submodule.span (ZMod 2) (Set.range (pairSum P ι))
      have sub : Set.range (pairSum P ι) ⊆ (V : Set _) := Submodule.subset_span
      refine (Set.ncard_le_ncard sub).trans ?_
      change Nat.card V ≤ _
      rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
      exact Nat.pow_le_pow_right (by decide) rank
    · apply (cyclicBreaks N).trans
      unfold N
      rw [Shared.PairDual.oppositeBreaks,readingBreaks]
      exact (Nat.add_le_add_right few 4).trans (le_max_left ..)
  omega

end GroupOptimization.DeltaModularIP
end
