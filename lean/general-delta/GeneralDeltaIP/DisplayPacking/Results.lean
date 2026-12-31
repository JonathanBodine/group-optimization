import GeneralDeltaIP.DisplayPacking.Weight
import GeneralDeltaIP.GraphDisplay.Results
import GeneralDeltaIP.TypeDisplay.Results
import GeneralDeltaIP.OrderDisplay.Results

/-! # A common packing estimate for the three local displays -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset
open scoped Classical

theorem LimitedLoad.increase {n : ℕ} {P : (Fin n → ℝ) → Prop} {L A B : ℝ}
    (h : LimitedLoad P L A) (le : A ≤ B) : LimitedLoad P L B :=
  fun g w p nn unit load ↦ (h g w p nn unit load).trans le

theorem displayPacking : DisplayPacking := by
  intro k
  obtain ⟨a,graph⟩ := graphDisplayBound k
  obtain ⟨b,types⟩ := typeDisplayBound k
  obtain ⟨c,order⟩ := orderDisplayBound k
  let B := a+b+c
  let L := 2 * (k+1)
  refine ⟨B + 3*k*L,?_⟩
  rintro n P ⟨Z,size,kind⟩
  let Q := fun y ↦ P y ∧ ∀ j ∈ Z, y j = 0
  have est : LimitedLoad Q (2 * ((k : ℝ) + 1)) (B : ℝ) := by
    rcases kind with h|h|h
    · exact LimitedLoad.increase (P := Q) (graph Q h) (Nat.cast_le.mpr (by unfold B; omega))
    · exact LimitedLoad.increase (P := Q) (types Q h) (Nat.cast_le.mpr (by unfold B; omega))
    exact LimitedLoad.increase (P := Q) (order Q h) (Nat.cast_le.mpr (by unfold B; omega))
  intro ι _ g w good nn unit load
  let clean := fun i ↦ ∀ j ∈ Z, g i j = 0
  have kept := est.restrict nn unit load (univ.filter clean)
    (fun i hi ↦ ⟨good i,(mem_filter.mp hi).2⟩)
  have drop := trace_charge nn load Z (univ.filter (fun i ↦ ¬ clean i)) (by
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold clean at h
    push Not at h
    exact h)
  have eq : 2 * ((k : ℝ) + 1) = (L : ℝ) := by simp [L]
  rw [eq] at drop
  rw [← sum_filter_add_sum_filter_not univ clean, Nat.cast_add,Nat.cast_mul]
  exact add_le_add kept (drop.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)))

end GroupOptimization.GeneralDeltaIP.Packing
