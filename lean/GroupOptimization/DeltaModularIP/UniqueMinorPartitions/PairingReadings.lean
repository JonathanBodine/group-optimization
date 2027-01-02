import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.ShoreSpectrum
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PairingReadingsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42 (Pairing readings). There is a perfect matching whose row sums span
a space of bounded dimension and which breaks only boundedly many neighboring pairs. -/
theorem pairingReadings (h : ℕ) (_hh : 1 ≤ h) :
    ∃ k : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : PathData n S T),
      3 ≤ n → AdmissiblePath h P → ∃ ι : Reading n → Reading n,
        PerfectMatching ι ∧
        finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (pairSum P ι))) ≤ k ∧
        (brokenReadings ι).ncard ≤ k := by
  obtain ⟨k,pairs⟩ := Shared.PairDual.uniform h
  refine ⟨k,?_⟩
  intro n S T _ _ P hn good
  obtain _|d := n
  · omega
  obtain ⟨Q,path,valid,base,jump⟩ := numberedPath P good
  obtain ⟨M,few,small⟩ := pairs Q path valid
  refine ⟨M.mate,⟨M.twice,M.diff⟩,?_,?_⟩
  · refine (finrank_span_le_ncard _ (Set.finite_range _)).trans ?_
    rwa [readingDifferences P M Q base jump]
  rwa [← readingBreaks M]

end GroupOptimization.DeltaModularIP
end
