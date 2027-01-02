import GroupOptimization.DeltaModularIP.Shared.Track.Lists
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.33 (Uncrossed strands). For a fixed positive border bound h, there is a k such that
the rows of each finite bordered chart of bound h split into at most k uncrossed strands. -/
theorem uncrossedStrands (h : ℕ) (_hh : 1 ≤ h) :
    ∃ k : ℕ, StrandBound h k := by
  obtain ⟨k, prepare⟩ := Shared.Track.prepare h
  refine ⟨k, ?_⟩
  intro R C S T _ _ _ _ B good
  obtain ⟨K, inst, N, L, size, tight, compat⟩ :=
    prepare good.1 good.2.1 (asChart B) (validChart B good.2.2)
  exact ⟨K, inst, N, ⟨L.place, L.pos, L.gap, L.base, L.distinct, L.read⟩, size, tight, compat⟩

end GroupOptimization.DeltaModularIP
end
