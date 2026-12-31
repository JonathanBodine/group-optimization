import GeneralDeltaChallenges.Marked
import GeneralDeltaIP.PackingDual.Results

/-! # From packing to a fractional cover of marked circuits -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem marked_cover {N h b p : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {a : Fin N → ℤ}
    (pack : Packed (Marked T a p) b) :
    ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℝ) ∧
      ∀ y, Marked T a p y → 1 ≤ c ⬝ᵥ realGain y := by
  let I : Box N := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp⟩
  let Ω := {x // Marked T a p x}
  have : Finite Ω := by
    apply Box.finite (I := I) (Q := Marked T a p)
    intro x hx i
    change 0 ≤ x i ∧ x i ≤ 1
    rcases hx.1.1.2.1 i with hi | hi <;> simp [hi]
  let : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨c,hc,budget,cover⟩ := PackingDual.feasible pack
    (fun j : Ω ↦ j.val) (fun j ↦ j.property)
  refine ⟨fun i ↦ (c i : ℝ),fun i ↦ Rat.cast_nonneg.mpr (hc i),?_,?_⟩
  · change (∑ i, (c i : ℝ)) ≤ (b : ℝ)
    exact_mod_cast budget
  intro x hx
  change 1 ≤ ∑ i, (c i : ℝ) * (x i : ℝ)
  exact_mod_cast cover ⟨x,hx⟩

end GroupOptimization.GeneralDeltaIP.Gain
