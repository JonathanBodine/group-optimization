import GeneralDeltaIP.ProductPacking.Union
import GeneralDeltaIP.PackingDual.Scale

/-!
# Bounding one factor of a product packing

Give each pair `(i,j)` weight `w i` and select one dominated witness.
The total weight is `m * ∑ i, w i`. The coordinate loads are bounded by
`m + ∑ i, w i`, so the scaled union bound rules out two large factors.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

variable {I : Type} [Fintype I] {m N : ℕ}

private theorem pair_load (f : I → Fin N → ℤ) (g : Fin m → Fin N → ℤ)
    (w : I → ℝ) (x : I → Fin m → Fin N → ℤ) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ a, ∑ i, w i * (f i a : ℝ) ≤ 1) (disj : ∀ a, ∑ j, g j a ≤ 1)
    (dom : ∀ i j a, x i j a ≤ f i a + g j a) (a : Fin N) :
    ∑ p : I × Fin m, w p.1 * (x p.1 p.2 a : ℝ) ≤ (m : ℝ) + ∑ i, w i := by
  have right : ∑ j, (g j a : ℝ) ≤ 1 := by exact_mod_cast disj a
  have total : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ hw i
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, w i * ((f i a : ℝ) + g j a) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
      exact_mod_cast dom i j a
    _ = (m : ℝ) * (∑ i, w i * (f i a : ℝ)) + (∑ i, w i) * (∑ j, (g j a : ℝ)) := by
      simp only [mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← sum_mul]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (by positivity) (cap a))
      (mul_le_of_le_one_right total right)

theorem productPacking : ProductPacking := by
  intro N b m I _ P Q f g w hp hq hw _ _ cap disj pair
  choose x good box using pair
  have total : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ hw i
  have bound := PackingDual.scale (P := fun z ↦ (P z ∨ Q z) ∧ ∀ a, 0 ≤ z a)
    (b := b + b) (packed_union_nonneg hp hq)
    (fun p : I × Fin m ↦ x p.1 p.2)
    (fun p ↦ ⟨good p.1 p.2, fun a ↦ (box p.1 p.2 a).1⟩)
    (fun p ↦ w p.1) (fun p ↦ hw p.1) ((m : ℝ) + ∑ i, w i) (by positivity)
    (pair_load f g w x hw cap disj (fun i j a ↦ (box i j a).2))
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, Nat.cast_add] at bound
  by_contra! large
  have big : 4 * (b : ℝ) < m := by exact_mod_cast large.2
  have hm : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) big
  have hw' : 0 < ∑ i, w i := lt_of_le_of_lt (by positivity) large.1
  linarith [mul_lt_mul_of_pos_right large.1 hm, mul_lt_mul_of_pos_right big hw']

end GroupOptimization.GeneralDeltaIP.Gain
