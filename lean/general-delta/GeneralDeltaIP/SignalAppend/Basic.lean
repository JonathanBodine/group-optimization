import GeneralDeltaChallenges.SignalAppend

/-! # Separating schedules in time and splitting the run at their boundary -/

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Function

theorem offsetTimes : OffsetTimes := by
  intro R C I J E V _ _ _ _ M N
  let first (p : I × V) := (N.test p.2 - M.time p.1).natAbs
  let second (p : E × J) := (N.time p.1 - M.test p.2).natAbs
  refine ⟨↑(univ.sup first + univ.sup second + 1 : ℕ), ?_, ?_⟩
  · intro i j
    have h : (N.test j - M.time i).natAbs ≤ univ.sup first :=
      le_sup (f := first) (mem_univ (i,j))
    omega
  · intro i j
    have h : (N.time i - M.test j).natAbs ≤ univ.sup second :=
      le_sup (f := second) (mem_univ (i,j))
    omega

theorem appendRuns_of_split (split' : SplitSum) : Append := by
  intro R C S T I J E V _ _ _ _ P o M N l before x z a b w
  have left (j : J) :
      collect (append M N l).row (atTest (append M N l) w (.inl j)) =
        collect M.row (atTest M (w ∘ Sum.inl) j) := by
    rw [show (append M N l).row = Sum.elim M.row N.row from rfl, split']
    have start : atTest (append M N l) w (.inl j) ∘ Sum.inl = atTest M (w ∘ Sum.inl) j := by
      funext i
      simp [append, atTest]
    have stop : atTest (append M N l) w (.inl j) ∘ Sum.inr = 0 := by
      funext i
      simp [append, atTest, (before.2 i j).not_ge]
    rw [start, stop, show collect N.row 0 = 0 by funext r; simp [collect], add_zero]
  have right (j : V) :
      collect (append M N l).row (atTest (append M N l) w (.inr j)) =
        collect M.row (w ∘ Sum.inl) + collect N.row (atTest N (w ∘ Sum.inr) j) := by
    rw [show (append M N l).row = Sum.elim M.row N.row from rfl, split']
    have all : atTest (append M N l) w (.inr j) ∘ Sum.inl = w ∘ Sum.inl := by
      funext i
      simp [append, atTest, before.1 i j]
    rw [all]
    rfl
  have total : collect (append M N l).row w =
      collect M.row (w ∘ Sum.inl) + collect N.row (w ∘ Sum.inr) := split' _ _ w
  constructor
  · rintro ⟨endState, tests⟩
    rw [total, ← add_assoc] at endState
    refine ⟨_, ⟨rfl, fun j ↦ ?_⟩, ⟨endState, fun j ↦ ?_⟩⟩
    · have h := tests (.inl j)
      rw [left] at h
      exact h
    · have h := tests (.inr j)
      rw [right, ← add_assoc] at h
      exact h
  · rintro ⟨_, ⟨rfl, testsM⟩, ⟨endState, testsN⟩⟩
    refine ⟨by rw [total, ← add_assoc]; exact endState, ?_⟩
    rintro (j | j)
    · rw [left]
      exact testsM j
    · rw [right, ← add_assoc]
      exact testsN j

end GroupOptimization.GeneralDeltaIP.Signal
