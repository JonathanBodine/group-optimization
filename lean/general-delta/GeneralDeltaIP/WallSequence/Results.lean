import GeneralDeltaChallenges.WallSequence
import GeneralDeltaIP.GridOpp.Results

/-! # Uniform thresholds and arbitrarily late successful trials -/

namespace GroupOptimization.GeneralDeltaIP.Wall

open Binary Relations Device Saturation Finset
open scoped Classical

theorem Patch.shrink {E : Type} {U : Space E} {m n : ℕ} (h : Patch U n)
    (le : m ≤ n) : Patch U m := by
  obtain ⟨S,reg,minor⟩ := h
  exact ⟨S,reg,minor.trans (Grid.gradient_minor le)⟩

namespace Thresholds

def wins (P : Pattern) {D p i : ℕ} {g : ℕ → ℕ} (a : Trial D p g i) (h r : ℕ) :=
  letI := a.finite
  ∃ (M : Type) (_ : Fintype M) (V W : Space M),
    Step (modTwo a.L) V h ∧ distance V W ≤ h ∧ P W r

/-- If no budget works on the sequence, use one failed demand for
each budget, then pass every cutoff in the bounded range at once. -/
theorem often (P : Pattern) (start : Start (@P)) : Often (@P) := by
  intro D p g settings a
  change ∃ h, ∀ r j, ∃ i ≥ j, wins (@P) (a i) h r
  by_contra! fails
  choose r j miss using fails
  obtain ⟨H,n,ok⟩ := start D p g settings r
  let i := max n ((range (H+1)).sup j)
  let := (a i).finite
  obtain ⟨h,le,hit⟩ := ok (a i).L (a i).good ((a i).patch.shrink (le_max_left n _))
  have late : j h ≤ i := (le_sup (f := j) (mem_range.mpr (Nat.lt_succ_of_le le))).trans
    (le_max_right n _)
  exact miss h i late hit

/-- If thresholds fail, the diagonal sequence defeats every budget
through its index. This contradicts recurrence at the chosen demand. -/
theorem start (P : Pattern) (often : Often (@P)) : Start (@P) := by
  intro D p g settings need
  by_contra fails
  have bad (i : ℕ) : ∃ a : Trial D p g i, ¬ ∃ h ≤ i, wins (@P) a h (need h) := by
    by_contra! ok
    apply fails
    refine ⟨i,i,?_⟩
    intro E inst L good patch
    exact ok ⟨E,inst,L,good,patch⟩
  choose a miss using bad
  obtain ⟨h,hit⟩ := often D p g settings a
  obtain ⟨i,le,win⟩ := hit (need h) h
  exact miss i ⟨h,le,win⟩

end Thresholds

theorem thresholds : Thresholds := fun P ↦
  ⟨Thresholds.often (@P),Thresholds.start (@P)⟩

end GroupOptimization.GeneralDeltaIP.Wall
