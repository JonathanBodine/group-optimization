import GroupOptimization.Regular.Basic

/-!
# Retaining unit entries after scaling

The Ghouila–Houri criterion lets us partition columns separately in every
scale class. Multiplying the row weights in a nonsingular minor gives
its absolute value up to one common positive factor.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset

variable {p n : ℕ} {M : Mat ℚ p n} {T : Mat ℤ p n} {u : Vec ℚ p} {t : Vec ℚ n}

theorem tu_rat (ht : TotallyUnimodular T) :
    (T.map fun z ↦ (z : ℚ)).IsTotallyUnimodular := by
  intro k f g hf hg
  obtain ⟨s, hs⟩ := ht k f g hf hg
  rw [submatrix_map, ← Int.cast_det, ← hs]
  exact ⟨s, by cases s <;> simp⟩

theorem tu_entry (ht : TotallyUnimodular T) (i : Fin p) (j : Fin n) (hne : T i j ≠ 0) :
    |(T i j : ℚ)| = 1 := by
  have h := (sign_iff_abs_le _).mp (ht.apply i j)
  have := abs_pos.mpr hne
  exact_mod_cast (show |T i j| = 1 by omega)

/-- Any disjoint rectangular blocks of a TU matrix can be kept, zeroing the rest. -/
theorem tu_blocks {α : Type} [DecidableEq α] (ht : TotallyUnimodular T)
    (a : Fin p → α) (b : Fin n → α) :
    TotallyUnimodular (fun i j ↦ if a i = b j then T i j else 0) := by
  classical
  apply (ghouilaHouri p n _).1.mpr
  intro S
  let Q x := S.filter fun j ↦ x = b j
  choose P hp hbal using fun x ↦ (ghouilaHouri p n T).1.mp ht (Q x)
  let U := S.filter fun j ↦ j ∈ P (b j)
  refine ⟨U, filter_subset _ _, fun i ↦ ?_⟩
  have hu : U.filter (fun j ↦ a i = b j) = P (a i) := by
    ext j
    constructor
    · intro h
      obtain ⟨hU, e⟩ := mem_filter.mp h
      rw [e]
      exact (mem_filter.mp hU).2
    · intro h
      obtain ⟨hS, e⟩ := mem_filter.mp (hp _ h)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS, e ▸ h⟩, e⟩
  have hc : (S \ U).filter (fun j ↦ a i = b j) = Q (a i) \ P (a i) := by
    rw [← hu]
    ext j
    simp only [Q, mem_filter, mem_sdiff]
    tauto
  simpa only [← sum_filter, hu, hc] using hbal (a i) i

theorem unit_block (ht : TotallyUnimodular T) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < t j)
    (he : ∀ i j, M i j = u i / t j * T i j) (i : Fin p) (j : Fin n) :
    unitPart M i j = if u i = t j then (T i j : ℚ) else 0 := by
  by_cases hz : T i j = 0
  · simp [unitPart, he, hz]
  have habs : |M i j| = u i / t j := by
    rw [he, abs_mul, tu_entry ht i j hz, mul_one, abs_of_pos (div_pos (hu i) (hv j))]
  unfold unitPart
  simp only [habs, div_eq_one_iff_eq (hv j).ne']
  split
  · rename_i h
    rw [he, h, div_self (hv j).ne', one_mul]
  · rfl

/-- Each nonvanishing maximal minor uses one factor from every column
and the row scales of the selected labels. -/
theorem scaled_minor (ht : TotallyUnimodular T) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < t j)
    (he : ∀ i j, M i j = u i / t j * T i j) (r : Fin n → Fin p)
    (hr : minor M r ≠ 0) : |minor M r| = (∏ j, u (r j)) * ∏ j, (t j)⁻¹ := by
  let B := (T.submatrix r id).map (fun z ↦ (z : ℚ))
  have hm : M.submatrix r id = Matrix.of fun i j ↦ u (r i) * ((t j)⁻¹ * B i j) := by
    ext i j
    exact (he (r i) j).trans (by simp [B, div_eq_mul_inv, mul_assoc])
  have hd : minor M r = (∏ j, u (r j)) * ((∏ j, (t j)⁻¹) * (↑(T.submatrix r id).det : ℚ)) := by
    rw [minor, hm, Int.cast_det]
    exact (det_mul_column (fun i ↦ u (r i)) (fun i j ↦ (t j)⁻¹ * B i j)).trans
      (congrArg ((∏ j, u (r j)) * ·) (det_mul_row (fun j ↦ (t j)⁻¹) B))
  have hne : (T.submatrix r id).det ≠ 0 := by
    intro hz
    simp [hd, hz] at hr
  have hb := (sign_iff_abs_le _).mp ((isTotallyUnimodular_iff _).mp ht n r id)
  have := abs_pos.mpr hne
  have habs : |(↑(T.submatrix r id).det : ℚ)| = 1 := by
    exact_mod_cast (show |(T.submatrix r id).det| = 1 by omega)
  rw [hd, abs_mul, abs_mul, habs, mul_one,
    abs_of_pos (prod_pos fun j _ ↦ hu (r j)), abs_of_pos (prod_pos fun j _ ↦ inv_pos.mpr (hv j))]

end GroupOptimization.Regular
