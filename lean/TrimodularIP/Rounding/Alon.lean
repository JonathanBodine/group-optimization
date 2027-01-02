import TrimodularIP.Rounding.IndependentSet

/-! # The average-degree independence bound for Lemma 8.7 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.LocalCounting

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Vertices of degree at most twice the mean account for at least half the graph. -/
private theorem half_low_degree {G : SimpleGraph ι} (ht : 0 < meanDegree G) :
    (Fintype.card ι : ℝ) ≤
      2 * ((univ.filter fun v ↦ ((nbr G v).card : ℝ) ≤ 2 * meanDegree G).card : ℝ) := by
  let t := meanDegree G
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    intro he
    simp [meanDegree, he] at ht
  have heq : ∑ v, ((nbr G v).card : ℝ) = t * Fintype.card ι :=
    (div_mul_cancel₀ _ hn).symm
  have hv (v : ι) : 2 * t ≤ ((nbr G v).card : ℝ) +
      (if ((nbr G v).card : ℝ) ≤ 2 * t then 2 * t else 0) := by
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · rw [add_zero]
      exact le_of_not_ge (by assumption)
  have hs := sum_le_sum (s := univ) (fun v _ ↦ hv v)
  rw [sum_add_distrib, heq, ← sum_filter, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at hs
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hs]

/-- Apply the bounded-degree estimate to the induced graph on low-degree vertices.
The logarithm is natural, and the bound holds for every mean degree above one. -/
theorem alon_average {G : SimpleGraph ι} (hloc : LocallyBipartite G) {A : ℕ}
    (hmax : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A)
    (h : 1 < meanDegree G) :
    (Fintype.card ι : ℝ) * Real.log (meanDegree G) ≤ 28 * meanDegree G * A := by
  let t := meanDegree G
  have ht : 0 < t := zero_lt_one.trans h
  let S := univ.filter fun v ↦ ((nbr G v).card : ℝ) ≤ 2 * t
  let e : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let H := G.comap e
  have hH : LocallyBipartite H := by
    intro v
    obtain ⟨c,hc⟩ := hloc (e v)
    exact ⟨c ∘ e, fun x y ↦ hc (e x) (e y)⟩
  have hm (T : Finset S) (hT : H.IsIndepSet (T : Set S)) : T.card ≤ A := by
    rw [← card_map e]
    apply hmax
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact hT ha hb (fun he ↦ hxy (congrArg e he))
  have hd (v : S) : ((nbr H v).card : ℝ) ≤ 2 * t := by
    have hsub : (nbr H v).map e ⊆ nbr G (e v) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_nbr.mpr ((mem_nbr (G := H) (v := v) (x := x)).mp hx)
    have hcard := card_le_card hsub
    rw [card_map] at hcard
    exact (Nat.cast_le.mpr hcard).trans (mem_filter.mp v.property).2
  have hb := boundedDegreeCount hH ht hm (by positivity : 0 ≤ 2 * t) hd
  rw [Fintype.card_coe] at hb
  have hs : (Fintype.card ι : ℝ) ≤ 2 * (S.card : ℝ) := half_low_degree (G := G) ht
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change (Fintype.card ι : ℝ) * Real.log t ≤ 28 * t * A
  linarith only [hb, mul_le_mul_of_nonneg_right hs (Real.log_nonneg h.le),
    mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ t * (A : ℝ))]

end GroupOptimization.TrimodularIP.LocalCounting
