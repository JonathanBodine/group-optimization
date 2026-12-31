import GeneralDeltaIP.PackingDual.Feasible
import GeneralDeltaIP.Threshold.Basic

/-! # Covering all positive words -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

/-- A bound on fractional packings of positive words gives a nonnegative
cover of at most the same cost. -/
theorem cover_of_packed {N h b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {F : Finset (Fin N)} (bound : Packed (PositiveWord T F) b) : WordCover T F b := by
  let I : Box N := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp⟩
  let Ω := {x // PositiveWord T F x}
  have : Finite Ω := by
    apply Box.finite (I := I) (Q := PositiveWord T F)
    intro x hx i
    change 0 ≤ x i ∧ x i ≤ 1
    rcases hx.2.1 i with hi | hi <;> simp [hi]
  let : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨c, hc, budget, cover⟩ := PackingDual.feasible bound
    (fun j : Ω ↦ j.val) (fun j ↦ j.property)
  refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Rat.cast_nonneg.mpr (hc i), ?_, ?_⟩
  · change (∑ i, (c i : ℝ)) ≤ (b : ℝ)
    exact_mod_cast budget
  · intro x hx
    change 1 ≤ ∑ i, (c i : ℝ) * (x i : ℝ)
    exact_mod_cast cover ⟨x, hx⟩

end GroupOptimization.GeneralDeltaIP.Gain
