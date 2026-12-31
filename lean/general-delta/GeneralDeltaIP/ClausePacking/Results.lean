import GeneralDeltaIP.ClausePacking.Color
import GeneralDeltaIP.OddWalks.Basic

/-! # Odd walks in disjoint regions give disjoint unbalanced projections -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

private theorem no_odd {W : Type} {G : Graph W} {B : Finset W} {c : W → Bool}
    (proper : Proper G B c) : ¬ Odd G B := by
  have parity {x y : W} {b : Bool} {l : ℕ} (walk : Walk G B 0 x y b l) :
      b = (c x != c y) := by
    induction walk with
    | nil => simp
    | @step x y z b l hx edge tail ih =>
      have flip : ∀ i j k : Bool, i ≠ j → (!(j != k)) = (i != k) := by decide
      rw [ih]
      exact flip _ _ _ (proper hx tail.start edge)
  rintro ⟨x, l, closed⟩
  simpa using parity closed

theorem preserve : Preserve := by
  intro V _ C r packing m B _ disjoint odd
  refine packing (fun i ↦ originals (B i)) ?_ ?_
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (disjoint ne)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro i balanced
    obtain ⟨c, proper⟩ := extend_proper (B i) C balanced
    exact no_odd proper (odd i)

end GroupOptimization.GeneralDeltaIP.Stable.Clause
