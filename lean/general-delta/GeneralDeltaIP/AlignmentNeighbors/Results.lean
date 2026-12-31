import GeneralDeltaChallenges.AlignmentTwins
import GeneralDeltaIP.AlignmentSubstitute.Results

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Timed

theorem neighborsOf (second : Second) (twins : Twins) : Neighbors := by
  intro R C S T A loc cols rows p q u v pq uv i j same
  have rev : Local (reversed A) := ⟨loc.across, loc.bound, loc.back, loc.test⟩
  have hit : A.jump (u j) (q i) = 1 := by
    rw [← same]
    exact (pq i i).mpr (.inl rfl)
  have next (k : ℤ) (ne : k ≠ j) (contact : A.jump (u k) (q i) = 1) :
      A.jump (p (i+1)) = A.jump (u k) := by
    rcases second (reversed A) rev q _ (reverseLine A p q pq) (u k) (rows (u k)) i contact
      with left | right
    · have eq : A.jump (u k) = A.jump (u j) :=
        (funext fun c ↦ twins A loc p q pq (u k) i ⟨left, contact⟩ c (cols c)).trans same
      have kj := (uv k j).mp (by rw [eq]; exact (uv j j).mpr (.inl rfl))
      have jk := (uv j k).mp (by rw [← eq]; exact (uv k k).mpr (.inl rfl))
      omega
    · have span : covers A q (u k) (i+1) := ⟨by simpa using contact, right⟩
      exact funext fun c ↦ (twins A loc p q pq (u k) (i+1) span c (cols c)).symm
  exact (second A loc u v uv (q i) (cols (q i)) j hit).imp
    (next (j-1) (by omega)) (next (j+1) (by omega))

end GroupOptimization.GeneralDeltaIP.Alignment
