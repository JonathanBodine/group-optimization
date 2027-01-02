import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.UndefinedProposalsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42, Claim (C3) (Broken mutual adjacencies). Assume the path of length n ≥ 3,
the strand bound k₁ = 2kTr and (T1)–(T2) from Step 1, and the proposal rule of Step 2 with a
matching completing the mutual pairs.
At most k₂ neighboring pairs in mutual pairs are broken. -/
theorem brokenMutualPairs (h kTr : ℕ) (_hh : 1 ≤ h) (_tr : StrandBound h kTr) :
    ∃ k₂ : ℕ, ∀ {n N : ℕ} {S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      (P : PathData n S T) (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)),
      3 ≤ n → AdmissiblePath h P → Fintype.card K ≤ 2 * kTr → ReadingStrands L → Proposals L F →
      ∀ ι : Reading n → Reading n, Completes F ι → (brokenMutual F ι).ncard ≤ k₂ := by
  obtain ⟨r, bound⟩ := siteBound h _hh
  refine ⟨2 * r, ?_⟩
  intro n N S T K _ _ _ P L F _ good _ _ _ ι _
  exact countReadings (bound P good) _

end GroupOptimization.DeltaModularIP
end
