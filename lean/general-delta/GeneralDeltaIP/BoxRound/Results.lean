import GeneralDeltaIP.WordVertex.Results
import GeneralDeltaIP.ThinLift.Transfer

/-! # Rounding an arbitrary real kernel vector of a TU matrix

Subtract the coordinatewise floor to obtain a unit box with an integral
right side. Restricting the correction to the free coordinates leaves
every integer coordinate unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

/-- A real kernel vector rounds to an integral kernel vector with strict
error less than one in each coordinate. -/
theorem round_kernel {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x : Fin N → ℝ) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, T *ᵥ y = 0 ∧ ∀ i, |x i - (y i : ℝ)| < 1 := by
  let f := fun i ↦ ⌊x i⌋
  let r := x - realGain f
  have bounds (i) : 0 ≤ r i ∧ r i < 1 :=
    ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  have supp : On (free r) r := by
    intro i hi
    by_contra hn
    exact hi (mem_free.mpr ⟨lt_of_le_of_ne (bounds i).1 (Ne.symm hn), (bounds i).2⟩)
  have rhs : realMatrix T *ᵥ r = realGain (-(T *ᵥ f)) := by
    unfold r
    rw [mulVec_sub, ht, zero_sub, real_image]
    ext
    simp [realGain]
  obtain ⟨u, hu, box, he, _, den⟩ := basicBox T (.of_tu tu full) (free r) ∅ r (-(T *ᵥ f))
    supp (fun i ↦ ⟨(bounds i).1, (bounds i).2.le⟩) rhs
  have ints : ∀ i, ∃ z : ℤ, u i = z := by simpa using den
  choose z hz using ints
  refine ⟨f + z, ?_, fun i ↦ ?_⟩
  · rw [show u = realGain z from funext hz, real_image] at he
    have eq : T *ᵥ z = -(T *ᵥ f) :=
      funext fun j ↦ Int.cast_injective (α := ℝ) (congrFun he j)
    rw [mulVec_add, eq, add_neg_cancel]
  · rw [Pi.add_apply, Int.cast_add, ← hz i, ← sub_sub]
    change |r i - u i| < 1
    by_cases hi : i ∈ free r
    · rw [abs_lt]
      constructor <;> linarith [mem_free.mp hi, box i]
    simp [supp i hi, hu i hi]

end GroupOptimization.GeneralDeltaIP.Gain
