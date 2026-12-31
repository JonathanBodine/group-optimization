import GeneralDeltaChallenges.BoxStep

/-! # Safe sets give feasible integer steps

Each rounded signed coordinate lies at most one half above the grid.
An integral pair bound can only be violated if both round up by a half
at a tight pair. If one endpoint moved, the pair then either gives a
conflict or forces the other endpoint to move as well.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {C : System V} {s : Step V} {x t : V → ℤ} {S : Finset V}

private theorem half (close : s.close x t) (sub : S ⊆ s.D) (i : Literal V) :
    (atLit (H := ℤ) (x + s.offset S) i : ℚ) ≤ atLit (grid t) i + 1 / 2 ∧
      ((atLit (H := ℤ) (x + s.offset S) i : ℚ) = atLit (grid t) i + 1 / 2 →
        i.1 ∈ s.D ∧ (i.1 ∈ S → i = s.pos i.1) ∧ (i.1 ∉ S → i = s.neg i.1)) := by
  rcases i with ⟨v,b⟩
  by_cases moved : v ∈ S
  · have change := sub moved
    cases b <;> cases h : s.dir v <;>
      simp [grid, close v, change, atLit, act, Step.pos, Step.offset, moved, h] <;>
      first | linarith | constructor <;> linarith
  by_cases change : v ∈ s.D
  · cases b <;> cases h : s.dir v <;>
      simp [grid, close v, change, atLit, act, Step.neg, Step.offset, moved, h] <;>
      first | linarith | constructor <;> linarith
  cases b <;> simp [grid, close v, change, atLit, act, Step.offset, moved]

private theorem cannot_move (safe : Motion.safe (s.rules C (grid t)) S)
    {i j : Literal V} (e : tight C (grid t) i j)
    (a : i.1 ∈ s.D ∧ (i.1 ∈ S → i = s.pos i.1) ∧ (i.1 ∉ S → i = s.neg i.1))
    (b : j.1 ∈ s.D ∧ (j.1 ∈ S → j = s.pos j.1) ∧ (j.1 ∉ S → j = s.neg j.1)) :
    i.1 ∉ S := by
  intro hi
  by_cases hj : j.1 ∈ S
  · apply safe.2 i.1 j.1 _ hi hj
    exact ⟨a.1,b.1,by rw [← a.2.1 hi, ← b.2.1 hj]; exact e⟩
  apply hj (safe.1.2 i.1 j.1 _ hi)
  exact ⟨a.1,b.1,by rw [← a.2.1 hi, ← b.2.2 hj]; exact e⟩

theorem safeStep : SafeStep := by
  intro V C s x t hx close reg S safe
  have h := half close safe.1.1
  constructor
  · intro i
    by_contra! bad
    have large : (C.upper i : ℚ) + 1 ≤ atLit (H := ℤ) (x + s.offset S) i := by
      exact_mod_cast (show C.upper i + 1 ≤ atLit (x + s.offset S) i by omega)
    linarith [(h i).1, reg.1 i]
  intro i j edge
  by_contra! bad
  have large : (C.bound i j : ℚ) + 1 ≤
      (atLit (H := ℤ) (x + s.offset S) i : ℚ) + atLit (H := ℤ) (x + s.offset S) j := by
    exact_mod_cast (show C.bound i j + 1 ≤
      atLit (x + s.offset S) i + atLit (x + s.offset S) j by omega)
  obtain ⟨hi,ei⟩ := h i
  obtain ⟨hj,ej⟩ := h j
  have bound := reg.2.1 i j edge
  have e : tight C (grid t) i j := ⟨edge,by linarith⟩
  have a := ei (by linarith)
  have b := ej (by linarith)
  have out := cannot_move safe e a b
  have rev : tight C (grid t) j i :=
    ⟨(signs C).symm edge,by rw [C.symm, add_comm]; exact e.2⟩
  have out' := cannot_move safe rev b a
  apply (not_lt_of_ge (hx.2 i j edge))
  simpa [atLit, Step.offset, out, out'] using bad

end GroupOptimization.GeneralDeltaIP.Stable.Box
