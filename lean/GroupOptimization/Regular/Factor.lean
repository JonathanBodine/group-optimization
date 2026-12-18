import GroupOptimization.Regular.Paths

/-!
# Extending a projective equivalence one row at a time

The component ratios supplied by the shortest-path argument give a rescaling
which accommodates a new row and preserves all earlier rows. Taking absolute
values moves the signs onto the TU matrix by row and column flips.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {M : Mat ℚ p n} {T : Mat ℤ p n} {a : Vec ℚ p} {b : Vec ℚ n}
  {R : Finset (Fin p)}

private theorem component_scales (h : Compatible T M) (hb : ∀ j, b j ≠ 0)
    (hs : ∀ i ∈ R, ∀ j, M i j * b j = a i * T i j) (r : Fin p) :
    ∃ c : Vec ℚ n, (∀ j, c j ≠ 0) ∧
      (∀ j k, (columnGraph T R).Reachable j k → c j = c k) ∧
      ∀ j, M r j * b j = c j * T r j := by
  let G := columnGraph T R
  let Hit (j k) := G.Reachable j k ∧ T r k ≠ 0
  let c j := if he : ∃ k, Hit j k then ratio M T b r he.choose else 1
  have hit (j k) (hk : Hit j k) : c j = ratio M T b r k := by
    have hex : ∃ l, Hit j l := ⟨k, hk⟩
    rw [show c j = _ from dite_eq_left hex]
    exact ratio_on_path h hb hs r _ _ (hex.choose_spec.1.symm.trans hk.1) hex.choose_spec.2 hk.2
  refine ⟨c, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
  · by_cases he : ∃ k, Hit j k
    · obtain ⟨k, hk⟩ := he
      rw [hit j k hk]
      exact div_ne_zero (mul_ne_zero ((h.pattern ..).not.mp hk.2) (hb k))
        (Int.cast_ne_zero.mpr hk.2)
    simp [c, he]
  · by_cases he : ∃ l, Hit j l
    · obtain ⟨l, hl⟩ := he
      exact (hit j l hl).trans (hit k l ⟨hjk.symm.trans hl.1, hl.2⟩).symm
    have hk : ¬ ∃ l, Hit k l :=
      fun ⟨l, hl⟩ ↦ he ⟨l, hjk.trans hl.1, hl.2⟩
    simp [c, he, hk]
  · by_cases hz : T r j = 0
    · simp [hz, (h.pattern ..).mp hz]
    rw [hit j j ⟨SimpleGraph.Reachable.refl _, hz⟩, ratio, div_mul_cancel₀ _
      (Int.cast_ne_zero.mpr hz)]

/-- Signed row and column scales on any requested row set. -/
theorem Compatible.factor (h : Compatible T M) (R : Finset (Fin p)) :
    ∃ (a : Vec ℚ p) (b : Vec ℚ n), (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
      ∀ i ∈ R, ∀ j, M i j * b j = a i * T i j := by
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun _ ↦ 1, by simp, by simp, by simp⟩
  | @insert r R _ ih =>
    obtain ⟨a, b, ha, hb, hs⟩ := ih
    obtain ⟨c, hc, hconst, hnew⟩ := component_scales h hb hs r
    let b' := fun j ↦ b j / c j
    have extend (i : Fin p) : ∃ s : ℚ, s ≠ 0 ∧
        (i ∈ insert r R → ∀ j, M i j * b' j = s * T i j) := by
      by_cases hir : i = r
      · subst i
        refine ⟨1, one_ne_zero, fun _ j ↦ ?_⟩
        dsimp only [b']
        rw [← mul_div_assoc, hnew, mul_div_cancel_left₀ _ (hc j), one_mul]
      by_cases hi : i ∈ R
      · by_cases hex : ∃ k, T i k ≠ 0
        · obtain ⟨k, hk⟩ := hex
          refine ⟨a i / c k, div_ne_zero (ha i) (hc k), fun _ j ↦ ?_⟩
          by_cases hz : T i j = 0
          · simp [hz, (h.pattern ..).mp hz]
          have hreach : (columnGraph T R).Reachable j k := by
            by_cases hjk : j = k
            · exact hjk ▸ SimpleGraph.Reachable.refl _
            exact (show (columnGraph T R).Adj j k from ⟨hjk, i, hi, hz, hk⟩).reachable
          dsimp only [b']
          rw [← mul_div_assoc, hs i hi, hconst _ _ hreach, div_mul_eq_mul_div]
        refine ⟨1, one_ne_zero, fun _ j ↦ ?_⟩
        have hz : T i j = 0 := by_contra fun h ↦ hex ⟨j, h⟩
        simp [hz, (h.pattern ..).mp hz]
      exact ⟨1, one_ne_zero, by simp [hir, hi]⟩
    choose a' ha' he using extend
    exact ⟨a', b', ha', fun j ↦ div_ne_zero (hb j) (hc j), he⟩

private def flipSign (x : ℚ) : ℤˣ := if x < 0 then -1 else 1

private theorem abs_flip (x : ℚ) : |x| * ((flipSign x : ℤ) : ℚ) = x := by
  by_cases h : x < 0
  · simp [flipSign, h, abs_of_neg h]
  simp [flipSign, h, abs_of_nonneg (le_of_not_gt h)]

private theorem flip_abs (x : ℚ) : x * ((flipSign x : ℤ) : ℚ) = |x| := by
  by_cases h : x < 0
  · simp [flipSign, h, abs_of_neg h]
  simp [flipSign, h, abs_of_nonneg (le_of_not_gt h)]

/-- Move all signs onto the integer TU matrix to obtain positive scales. -/
theorem Compatible.scalable (h : Compatible T M) : Scalable M := by
  obtain ⟨a, b, ha, hb, hs⟩ := h.factor univ
  refine ⟨_, fun i ↦ |a i|, fun j ↦ |b j|,
    tu_signs h.tu (fun i ↦ flipSign (a i)) (fun j ↦ flipSign (b j)),
    fun i ↦ abs_pos.mpr (ha i), fun j ↦ abs_pos.mpr (hb j), fun i j ↦ ?_⟩
  rw [Int.cast_mul, Int.cast_mul, div_mul_eq_mul_div, eq_div_iff (abs_ne_zero.mpr (hb j))]
  calc
    M i j * |b j| = M i j * b j * ((flipSign (b j) : ℤ) : ℚ) := by
      rw [mul_assoc, flip_abs]
    _ = _ := by
      rw [hs i (mem_univ i), ← mul_assoc, ← mul_assoc, abs_flip]

end GroupOptimization.Regular
