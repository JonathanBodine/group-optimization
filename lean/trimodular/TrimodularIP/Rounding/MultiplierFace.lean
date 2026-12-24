import TrimodularIP.Rounding.MinimizePrices
import TrimodularIP.Rounding.TightMarks

/-! # The full zero-price face used in Lemma 8.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Marked
open Circuits Sites Representatives Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {X : κ → ι} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {a : κ → ℝ}

/-- Sum one witness per coordinate, permitting forced zero coordinates. -/
theorem cover_positive (W : Submodule ℝ (ι → ℝ)) :
    ∃ w ∈ W, 0 ≤ w ∧ ∀ y ∈ W, 0 ≤ y → support y ⊆ support w := by
  have aux (i : ι) : ∃ x ∈ W, 0 ≤ x ∧ ∀ y ∈ W, 0 ≤ y → y i ≠ 0 → 0 < x i := by
    by_cases h : ∃ y ∈ W, 0 ≤ y ∧ y i ≠ 0
    · obtain ⟨y, hy, hp, hn⟩ := h
      exact ⟨y, hy, hp, fun _ _ _ _ ↦ lt_of_le_of_ne (hp i) hn.symm⟩
    exact ⟨0, W.zero_mem, le_rfl, fun y hy hp hn ↦ (h ⟨y, hy, hp, hn⟩).elim⟩
  choose x hx hp he using aux
  refine ⟨∑ i, x i, W.sum_mem (fun i _ ↦ hx i), sum_nonneg (fun i _ ↦ hp i), ?_⟩
  intro y hy hn i hi
  change (∑ j, x j) i ≠ 0
  rw [Finset.sum_apply]
  exact (lt_of_lt_of_le (he i y hy hn hi)
    (single_le_sum (f := fun j ↦ x j i) (fun j _ ↦ hp j i) (mem_univ i))).ne'

/-- The union of the supports on the zero-price face has a single
witness u, and the minimizing multipliers vanish off its support. -/
theorem multiplier_face (hv : UnitSpace V) (hc : Price V c) (X : κ → ι) :
    ∃ (a : κ → ℝ) (u : ι → ℝ), a ∈ Set.Icc 0 1 ∧ Price V (adjusted X c a) ∧
      u ∈ V ∧ 0 ≤ u ∧ adjusted X c a u = 0 ∧
      (∀ v ∈ V, 0 ≤ v → adjusted X c a v = 0 → support v ⊆ support u) ∧
      ∀ i, X i ∉ support u → a i = 0 := by
  obtain ⟨a,ha,hd,hm⟩ := minimizing_multiplier hc X
  let W := V ⊓ LinearMap.ker (adjusted X c a)
  obtain ⟨u,hu,hup,hcov⟩ := cover_positive W
  refine ⟨a,u,ha,hd,hu.1,hup,hu.2,fun v h hp hz ↦ hcov v ⟨h,hz⟩ hp,?_⟩
  intro i hi
  by_contra he
  obtain ⟨q,hq,hp,hi',hz⟩ := positive_forces_tight hv ha hd hm i
    (lt_of_le_of_ne (ha.1 i) (Ne.symm he))
  exact hi (hcov (realVec q) ⟨hq.elementary.mem,hz⟩
    (fun j ↦ by simpa using hp j) (by simpa using hi'))

omit [Fintype ι] in
/-- On a nonnegative vector the total price drop is between zero and
s(x)/M₁. -/
theorem adjusted_bounds (ha : a ∈ Set.Icc 0 1) (X : κ → ι)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) (hx : 0 ≤ x) :
    c x - (1 / 10^6) * (∑ i, x (X i)) ≤ adjusted X c a x ∧ adjusted X c a x ≤ c x := by
  rw [adjusted_apply, mul_sum]
  constructor
  · refine sub_le_sub_left (sum_le_sum fun k _ ↦ ?_) _
    apply mul_le_mul_of_nonneg_right _ (hx _)
    exact div_le_div_of_nonneg_right (sub_le_self _ (ha.1 _)) (by norm_num)
  · exact sub_le_self _ (sum_nonneg fun k _ ↦
      mul_nonneg (div_nonneg (sub_nonneg.mpr (ha.2 _)) (by norm_num)) (hx _))

/-- A positive circuit using a mark with zero multiplier costs at least
1/M₁, strictly more than δ. -/
theorem unused_price (hv : UnitSpace V) (ha : a ∈ Set.Icc 0 1)
    (hd : Price V (adjusted X c a)) {i : κ} (hi : a i = 0)
    {q : ι → ℤ} (hq : Circuit V q) (hp : 0 ≤ q) (hi' : q (X i) ≠ 0) :
    (1 : ℝ) / 10^6 ≤ c (realVec q) := by
  have h := hd (realVec q) hq.elementary.mem (fun j ↦ by simpa using hp j)
  rw [adjusted_apply] at h
  have he : realVec q (X i) = 1 := by
    simp [(binary hv hq hp _).resolve_left hi']
  refine le_trans ?_ (sub_nonneg.mp h)
  have hs := single_le_sum (s := univ)
      (f := fun j ↦ ((1 - a j) / 10^6) * realVec q (X j))
      (fun j _ ↦ mul_nonneg (div_nonneg (sub_nonneg.mpr (ha.2 _))
        (by norm_num)) (by simpa using hp (X j))) (mem_univ i)
  simpa only [hi, sub_zero, he, mul_one] using hs

end GroupOptimization.TrimodularIP.Marked
