import GeneralDeltaChallenges.OddCenters
import GeneralDeltaIP.OddWalks.Basic
import Mathlib.Data.Nat.Find

/-! # Distances and parity from shortest walks

For each ordered pair choose a minimum-length walk and record its
parity. Unreachable pairs receive distance g. If two nearby adjacent
vertices had the same parity, joining their chosen walks across that
edge would give a shorter odd closed walk.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open scoped Classical

private theorem shortest {V : Type} (G : Graph V) (A : Finset V)
    (a : V → ℤ) (g : ℕ) (x y : V) :
    ∃ l b, (∀ c n, Walk G A a x y c n → l ≤ n) ∧
      (Walk G A a x y b l ∨ (l = g ∧ ∀ c n, ¬ Walk G A a x y c n)) := by
  by_cases reach : ∃ n c, Walk G A a x y c n
  · obtain ⟨b, path⟩ := Nat.find_spec reach
    exact ⟨_, b, fun c _ h ↦ Nat.find_min' reach ⟨c, h⟩, Or.inl path⟩
  have none (c n) : ¬ Walk G A a x y c n := fun h ↦ reach ⟨n, c, h⟩
  exact ⟨g, false, fun c n h ↦ (none c n h).elim, Or.inr ⟨rfl, none⟩⟩

theorem roadMap : RoadMap := by
  intro V _ G A a g girth
  choose dist color lower chosen using shortest G A a g
  refine ⟨dist, color, fun _ _ _ _ h ↦ lower _ _ _ _ h, ?_, ?_⟩
  · intro z _ x hx y hy adj
    have edge := Walk.edge a hx hy adj
    rcases chosen z y with path | ⟨dy, miss⟩
    · exact lower _ _ _ _ (path.append edge.reverse)
    rcases chosen z x with path | ⟨dx, _⟩
    · exact (miss _ _ (path.append edge)).elim
    omega
  intro z _ x hx y hy adj small same
  obtain left | ⟨dx, _⟩ := chosen z x
  · obtain right | ⟨dy, _⟩ := chosen z y
    · have odd := (left.append (Walk.edge a hx hy adj)).append right.reverse
      have parity : (color z x ^^ true ^^ color z y) = true := by
        rw [same]
        cases color z y <;> rfl
      rw [parity] at odd
      have := girth _ _ odd
      omega
    omega
  omega

end GroupOptimization.GeneralDeltaIP.Stable
