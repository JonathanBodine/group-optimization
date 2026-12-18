import GroupOptimization.Regular.Blocks
import GroupOptimization.Regular.Rank

/-!
# The rank estimate for a diagonally scaled TU matrix

Paper II, Theorem 1.6 after the regularity test of Lemma 12.1.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset

variable {p n : ℕ} {A M : Mat ℚ p n} {T : Mat ℤ p n} {u : Vec ℚ p} {t : Vec ℚ n}
  {r : Fin n → Fin p}

theorem scaled_exchange (ht : TotallyUnimodular T) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < t j)
    (he : ∀ i j, M i j = u i / t j * T i j) : RespectsExchange M u := by
  intro s i j hs hj hlt
  let f := Function.update s j i
  have hf : minor M f ≠ 0 := by
    unfold f
    rw [minor_update hs]
    exact mul_ne_zero hj hs
  rw [scaled_minor ht hu hv he _ hf, scaled_minor ht hu hv he _ hs]
  apply mul_lt_mul_of_pos_right _ (prod_pos fun k _ ↦ inv_pos.mpr (hv k))
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun k ↦ u (s k)) (mem_univ j)]
  have hprod : (∏ k ∈ univ.erase j, u (f k)) = ∏ k ∈ univ.erase j, u (s k) := by
    apply prod_congr rfl
    intro k hk
    rw [show f k = s k from Function.update_of_ne (mem_erase.mp hk).1 _ _]
  change u (f j) * (∏ k ∈ univ.erase j, u (f k)) < _
  rw [hprod, show f j = i from Function.update_self ..]
  exact mul_lt_mul_of_pos_right hlt (prod_pos fun k _ ↦ hu (s k))

private def projectAway (t : Vec ℚ n) (a : ℚ) : Vec ℚ n →ₗ[ℚ] Vec ℚ n where
  toFun x j := if a = t j then 0 else x j
  map_add' x y := by ext j; split <;> simp_all
  map_smul' c x := by ext j; split <;> simp_all

theorem scaled_rank (h : Scalable M) (hb : M.submatrix r id = 1) :
    (M - unitPart M).rank + 1 ≤ (magnitudes M).card := by
  obtain ⟨T, u, t, ht, hu, hv, he⟩ := h
  have hr : minor M r ≠ 0 := by simp [minor, hb]
  apply error_rank hr (scaled_exchange ht hu hv he)
  · intro j
    ext k
    have hentry : M (r j) k = if j = k then 1 else 0 :=
      (congrFun (congrFun hb j) k).trans Matrix.one_apply
    change M (r j) k - (if |M (r j) k| = 1 then M (r j) k else 0) = 0
    rw [hentry]
    split <;> norm_num
  · intro a
    refine ⟨projectAway t a, fun i hi ↦ ?_⟩
    ext j
    change (if a = t j then 0 else M i j) = M i j - unitPart M i j
    rw [unit_block ht hu hv he, hi]
    split
    · rename_i hj
      rw [he, hi, hj, div_self (hv j).ne', one_mul, sub_self]
    · simp

theorem magnitudes_normalize_le (hr : minor A r ≠ 0) :
    (magnitudes (normalize A r)).card ≤ (magnitudes A).card := by
  let f := fun x : ℚ ↦ x * |minor A r|
  have hin : Function.Injective f := fun _ _ h ↦ mul_right_cancel₀ (abs_ne_zero.mpr hr) h
  rw [← card_image_of_injective _ hin]
  apply card_le_card
  intro d hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨hne, hmem⟩ := mem_erase.mp hx
  obtain ⟨s, _, rfl⟩ := mem_image.mp hmem
  refine mem_erase.mpr ⟨mul_ne_zero hne (abs_ne_zero.mpr hr), mem_image.mpr ⟨s, mem_univ _, ?_⟩⟩
  rw [← minor_normalize_mul hr s, abs_mul]

end GroupOptimization.Regular
