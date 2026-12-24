import TrimodularIP.Sites.Dual
import TrimodularIP.Representatives.Integral

/-!
# Rounding marked coordinates, Lemma 2.2

For domination, take a nonnegative representative of the residual form and
restore the fractional marks. Round the resulting coordinate row inside its
floor/ceiling box. On the coordinates below one the objective counts newly
retained positions, while coordinates already at least one stay retained.
The same rounding in the dual finds one part at a time of the exact split.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

/-- The row X(S) of the paper. -/
def marks (S : Finset ι) : ι → ℝ := fun i ↦ if i ∈ S then 1 else 0

theorem marks_dot (S : Finset ι) (x : ι → ℝ) :
    marks S ⬝ᵥ x = ∑ i ∈ S, x i := by
  simp [marks, dotProduct, ite_mul]

/-- The lattice-integrality hypothesis suffices for rounding in the
orthogonal complement. No ambient integral extension is part of the input. -/
theorem round_integral (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {y : ι → ℝ} (hi : IntegralOn V y) (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a : ι → ℤ, (∀ w ∈ V, realVec a ⬝ᵥ w = y ⬝ᵥ w) ∧
      (∀ i, ⌊y i⌋ ≤ a i ∧ a i ≤ ⌈y i⌉) ∧ f y ≤ f (realVec a) := by
  obtain ⟨b, _, hb, _⟩ := integralSignedMinimum hv hi (x := 0) le_rfl
  obtain ⟨a, ha, hbox, hf⟩ := round_row ht (b := b) (y := y) (fun w hw ↦ (hb w hw).symm) f
  exact ⟨a, fun w hw ↦ (ha w hw).trans (hb w hw), hbox, hf⟩

/-- A nonnegative integral row covering fractional marks can be rounded
to an integral covering of at least the fractional number of marks. -/
theorem round_marks (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {y : ι → ℝ} (hi : IntegralOn V y) (S : Finset ι)
    (hy : 0 ≤ y) {t : ℝ} (h1 : t ≤ 1) (hlo : ∀ i ∈ S, t ≤ y i) :
    ∃ U ⊆ S, t * S.card ≤ (U.card : ℝ) ∧
      ∀ x ∈ V, 0 ≤ x → ∑ i ∈ U, x i ≤ y ⬝ᵥ x := by
  let T := S.filter fun i ↦ y i < 1
  have ts : T ⊆ S := filter_subset _ _
  obtain ⟨a, ha, hb, hf⟩ := round_integral hv ht hi (row (marks T))
  change marks T ⬝ᵥ y ≤ marks T ⬝ᵥ realVec a at hf
  rw [marks_dot, marks_dot] at hf
  let U := S.filter fun i ↦ 0 < a i
  have us : U ⊆ S := filter_subset _ _
  have an (i : ι) : 0 ≤ a i := (Int.floor_nonneg.mpr (hy i)).trans (hb i).1
  have low (i : ι) (hi : i ∈ T) : marks U i = realVec a i := by
    obtain ⟨his, hil⟩ := mem_filter.mp hi
    have hle : a i ≤ 1 := (hb i).2.trans (Int.ceil_le.mpr (by simpa using hil.le))
    have h := an i
    rcases (show a i = 0 ∨ a i = 1 by omega) with he | he <;> simp [marks, U, his, he]
  have high (i : ι) (hi : i ∈ S \ T) : marks U i = 1 := by
    obtain ⟨his, hit⟩ := mem_sdiff.mp hi
    have hyl : 1 ≤ y i := le_of_not_gt (fun h ↦ hit (mem_filter.mpr ⟨his, h⟩))
    have hge : 1 ≤ a i := (Int.le_floor.mpr (by simpa using hyl)).trans (hb i).1
    simp [marks, U, his, show 0 < a i by omega]
  refine ⟨U, us, ?_, fun x hx hn ↦ ?_⟩
  · have count : ∑ i ∈ S, marks U i = (U.card : ℝ) := by
      rw [← sum_subset us (by intro i _ hu; simp [marks, hu])]
      rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (by intro i hi; simp [marks, hi])]
      simp
    rw [← count, ← sum_sdiff ts]
    have hlo' : ∑ _i ∈ T, t ≤ ∑ i ∈ T, y i := sum_le_sum fun i hi ↦ hlo i (ts hi)
    have high' : ∑ _i ∈ S \ T, t ≤ ∑ i ∈ S \ T, marks U i :=
      sum_le_sum fun i hi ↦ h1.trans_eq (high i hi).symm
    rw [sum_congr rfl low]
    exact le_trans (show t * S.card ≤ ∑ _i ∈ S \ T, t + ∑ _i ∈ T, t by
      rw [sum_sdiff ts]; simp [mul_comm]) (add_le_add high' (hlo'.trans hf))
  · rw [← ha x hx, ← marks_dot]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hn i)
    by_cases hi : i ∈ U
    · have hp : 1 ≤ a i := (mem_filter.mp hi).2
      simp only [marks, ite_eq_left hi, realVec_apply]
      exact_mod_cast hp
    simpa [marks, hi] using an i

/-- Lemma 2.2(a), domination rounding on the entire cone. -/
theorem domination_rounding (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {a : ι → ℝ} (hi : IntegralOn V a) (S : Finset ι)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : ∀ x ∈ V, 0 ≤ x → t * ∑ i ∈ S, x i ≤ a ⬝ᵥ x) :
    ∃ U ⊆ S, t * S.card ≤ (U.card : ℝ) ∧
      ∀ x ∈ V, 0 ≤ x → ∑ i ∈ U, x i ≤ a ⬝ᵥ x := by
  let f := row (a - t • marks S)
  have hn (x : ι → ℝ) (hx : x ∈ V) (h0 : 0 ≤ x) : 0 ≤ f x := by
    change 0 ≤ (a - t • marks S) ⬝ᵥ x
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, marks_dot, sub_nonneg]
    exact hd x hx h0
  obtain ⟨w, hw, he⟩ := nonneg_dual f hn
  let y := w + t • marks S
  have hy (x : ι → ℝ) (hx : x ∈ V) : y ⬝ᵥ x = a ⬝ᵥ x := by
    rw [add_dotProduct, he x hx]
    change (a - t • marks S) ⬝ᵥ x + _ = _
    rw [sub_dotProduct, sub_add_cancel]
  have hiy : IntegralOn V y := fun q hq ↦ by rw [hy _ hq]; exact hi q hq
  have hpos : 0 ≤ y := by
    intro i
    have hm : 0 ≤ marks S i := by unfold marks; split <;> norm_num
    exact add_nonneg (hw i) (mul_nonneg ht0 hm)
  have hy' (i : ι) (hi : i ∈ S) : t ≤ y i := by
    have h : 0 ≤ w i := hw i
    simpa [y, marks, hi] using le_add_of_nonneg_left (a := t) h
  obtain ⟨U, us, hu, hdom⟩ := round_marks hv ht hiy S hpos ht1 hy'
  exact ⟨U, us, hu, fun x hx hn ↦ (hdom x hx hn).trans_eq (hy x hx)⟩

/-- Select an entire class in an equidistributed partition. The equality
is on all of V, including vectors outside the positive cone. -/
theorem select_one_part (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {a : ι → ℝ} (hi : IntegralOn V a) (S : Finset ι) {p : ℕ} (hp : 0 < p)
    (he : ∀ x ∈ V, ∑ i ∈ S, x i = (p : ℝ) * (a ⬝ᵥ x)) :
    ∃ U ⊆ S, ∀ x ∈ V, ∑ i ∈ U, x i = a ⬝ᵥ x := by
  let y := (p : ℝ)⁻¹ • marks S
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hy (x : ι → ℝ) (hx : x ∈ V) : y ⬝ᵥ x = a ⬝ᵥ x := by
    rw [smul_dotProduct, smul_eq_mul, marks_dot, he x hx, inv_mul_cancel_left₀]
    exact_mod_cast hp.ne'
  have hiy : IntegralOn V y := fun q hq ↦ by rw [hy _ hq]; exact hi q hq
  obtain ⟨b, hb, hbox, _⟩ := round_integral hv ht hiy 0
  let U := S.filter fun i ↦ b i = 1
  have hu : realVec b = marks U := by
    ext i
    obtain ⟨hl, hr⟩ := hbox i
    by_cases hi : i ∈ S
    · have hv : y i = (p : ℝ)⁻¹ := by simp [y, marks, hi]
      have h0 : 0 ≤ b i := (Int.floor_nonneg.mpr (by rw [hv]; positivity)).trans hl
      have h1 : b i ≤ 1 := hr.trans (Int.ceil_le.mpr (by
        rw [hv, Int.cast_one]; exact inv_le_one_of_one_le₀ hp'))
      rcases (show b i = 0 ∨ b i = 1 by omega) with h | h <;> simp [marks, U, hi, h]
    · simp [y, marks, hi] at hl hr
      simp [marks, U, hi, show b i = 0 by omega]
  refine ⟨U, filter_subset _ _, fun x hx ↦ ?_⟩
  rw [← marks_dot, ← hu, hb x hx, hy x hx]

/-- Exact splitting into any positive number of classes. The zero case
is excluded, and parts may be empty. -/
theorem split_mark_sum (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {a : ι → ℝ} (hi : IntegralOn V a) (S : Finset ι) (p : ℕ) (hp : 0 < p)
    (he : ∀ x ∈ V, ∑ i ∈ S, x i = (p : ℝ) * (a ⬝ᵥ x)) :
    ∃ C : Fin p → Finset ι, (∀ j, C j ⊆ S) ∧
      (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧ (∀ i ∈ S, ∃ j, i ∈ C j) ∧
      ∀ j, ∀ x ∈ V, ∑ i ∈ C j, x i = a ⬝ᵥ x := by
  induction p generalizing S with
  | zero => omega
  | succ p ih =>
    by_cases hz : p = 0
    · subst p
      exact ⟨fun _ ↦ S, fun _ ↦ subset_rfl, fun j k h ↦ (h (Fin.ext (by omega))).elim,
        fun _ h ↦ ⟨0, h⟩, fun _ x hx ↦ by simpa using he x hx⟩
    obtain ⟨U, hus, hu⟩ := select_one_part hv ht hi S hp he
    have hr (x : ι → ℝ) (hx : x ∈ V) : ∑ i ∈ S \ U, x i = (p : ℝ) * (a ⬝ᵥ x) := by
      have h := sum_sdiff hus (f := x)
      rw [hu x hx, he x hx, Nat.cast_succ] at h
      linarith
    obtain ⟨R, hsub, hd, hc, hb⟩ := ih _ (Nat.pos_of_ne_zero hz) hr
    let C : Fin (p + 1) → Finset ι := Fin.cons U R
    have hdis (j : Fin p) : Disjoint U (R j) :=
      disjoint_left.mpr fun i hi hir ↦ (mem_sdiff.mp (hsub j hir)).2 hi
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa [C] using hus
      | succ j => simpa [C] using (hsub j).trans (sdiff_subset (s := S) (t := U))
    · intro j k hjk
      cases j using Fin.cases <;> cases k using Fin.cases <;> simp [C] at *
      · apply hdis
      · exact (hdis _).symm
      · exact hd _ _ hjk
    · intro i his
      by_cases h : i ∈ U
      · exact ⟨0, by simpa [C] using h⟩
      obtain ⟨j, hj⟩ := hc i (mem_sdiff.mpr ⟨his, h⟩)
      exact ⟨j.succ, by simpa [C] using hj⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa [C] using hu
      | succ j => simpa [C] using hb j

/-- Lemma 2.2(a,b), the two existence statements for a TU equation
matrix. The construction and its bit complexity are separate obligations. -/
theorem tu_mark_rounding [Fintype κ] {T : Matrix κ ι ℤ} (hT : T.IsTotallyUnimodular)
    (S : Finset ι) :
    (∀ a : ι → ℝ, IntegralOn (null T) a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∀ x ∈ null T, 0 ≤ x → t * ∑ i ∈ S, x i ≤ a ⬝ᵥ x) →
      ∃ U ⊆ S, t * S.card ≤ (U.card : ℝ) ∧
        ∀ x ∈ null T, 0 ≤ x → ∑ i ∈ U, x i ≤ a ⬝ᵥ x) ∧
    (∀ p : ℕ, p = 2 ∨ p = 3 → IntegralOn (null T) ((p : ℝ)⁻¹ • marks S) →
      ∃ C : Fin p → Finset ι, (∀ j, C j ⊆ S) ∧
        (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧ (∀ i ∈ S, ∃ j, i ∈ C j) ∧
        ∀ j, ∀ x ∈ null T, ∑ i ∈ C j, x i = (∑ i ∈ S, x i) / (p : ℝ)) := by
  have hv := UnitSpace.of_null hT
  have ht := UnitSpace.of_orth_null hT
  refine ⟨fun _ hi _ hl hu hd ↦ domination_rounding hv ht hi S hl hu hd, ?_⟩
  intro p hp hi
  have hpos : 0 < p := by omega
  have he (x : ι → ℝ) : ((p : ℝ)⁻¹ • marks S) ⬝ᵥ x = (∑ i ∈ S, x i) / (p : ℝ) := by
    rw [smul_dotProduct, smul_eq_mul, marks_dot, div_eq_inv_mul]
  obtain ⟨C, hc, hd, hu, hs⟩ := split_mark_sum hv ht hi S p hpos (by
    intro x _
    rw [he, mul_div_cancel₀]
    exact_mod_cast hpos.ne')
  exact ⟨C, hc, hd, hu, fun j x hx ↦ (hs j x hx).trans (he x)⟩

end GroupOptimization.TrimodularIP.Sites
