import GeneralDeltaIP.ClosedGrid.Sites
import GeneralDeltaIP.GainPivot.Results
import GeneralDeltaIP.Interpolation.Results
import Mathlib.Analysis.Convex.Caratheodory

/-! # Lattice interpolation on the hull of supported words

Extract a finite convex combination of sites. Interpolation with the
trivial label and zero cost recovers the target while pins enforce the
support restriction.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private def pins (F : Finset (Fin N)) : Box N where
  lower := 0
  upper := fun i ↦ if i ∈ F then 1 else 0
  bounds := by intro i; split <;> simp

private theorem pins_iff {F : Finset (Fin N)} {x : Fin N → ℤ} :
    (pins F).Contains x ↔ On F x ∧ ∀ i, x i = 0 ∨ x i = 1 := by
  simp only [Box.Contains, pins, Pi.zero_apply]
  constructor
  · intro h
    constructor
    · intro i hi
      have := h i
      rw [ite_eq_right hi] at this
      exact le_antisymm this.2 this.1
    · intro i
      have := h i
      split at this <;> omega
  rintro ⟨hs, hb⟩ i
  split
  · have := hb i
    omega
  · simp [hs i ‹i ∉ F›]

theorem ClosedGrid.of_interpolation (solve : InterpolationAt T W (0 : Fin N → Unit) Q)
    (F : Finset (Fin N)) : ClosedGrid T W F Q := by
  intro p hp
  obtain ⟨ι, hι, q, w, hq, _, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have mem (i : ι) : q i ∈ sites T W F Q := hq ⟨i, rfl⟩
  have rep (i : ι) : ∃ x : Fin N → ℤ, (pins F).Contains x ∧ T *ᵥ x = 0 ∧
      (∃ z : Fin r → ℤ, W *ᵥ x = (Q : ℤ) • p + (Q : ℤ) • z) ∧
      realGain (W *ᵥ x) = q i := by
    obtain ⟨u, ⟨x, hx, bx, ht, hu⟩, eq⟩ := mem i
    exact ⟨x, pins_iff.mpr ⟨hx, bx⟩, ht, ⟨u - p, by rw [hu, smul_sub, add_sub_cancel]⟩,
      by rw [hu, eq]⟩
  choose x hx ht hu eq using rep
  have mean (j : Fin r) : ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (((Q : ℤ) • p) j : ℝ) := by
    rw [← funext eq] at he
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realGain] using congrFun he j
  obtain ⟨y, hy, hty, _, hwy, _⟩ := solve (pins F) 0 ((Q : ℤ) • p) 0 0 x w
    (fun i ↦ ⟨hx i, ht i, Subsingleton.elim _ _, hu i⟩) (fun i ↦ (hw i).le) hs mean
  exact ⟨y, (pins_iff.mp hy).1, (pins_iff.mp hy).2, hty, hwy⟩

theorem gridInterpolation : GridInterpolation := by
  intro N h r B d T W hr hB hd split s F
  obtain ⟨J, hj⟩ := s.pivot
  have full := fullGains_of_pivot T W J d hj (s.bound J)
  have solve := interpolation T W (0 : Fin N → Unit) B d hB hd hr split full
  rw [Fintype.card_unit] at solve
  exact ClosedGrid.of_interpolation solve F

end GroupOptimization.GeneralDeltaIP.Gain
