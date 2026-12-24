import TrimodularIP.Negative.Chart

/-!
# Integral sums of positions

Each copy has its own index. Coordinate restrictions and repeated marks
therefore use the same lemmas as ordinary marks.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ}

/-- Real evaluation of an integral row. -/
def pay (a : ι → ℤ) := row (realVec a)

@[simp] theorem pay_cast (a q : ι → ℤ) :
    pay a (realVec q) = ((a ⬝ᵥ q : ℤ) : ℝ) := realVec_dot _ _

omit [Fintype ι] in
theorem cast_nn (ha : 0 ≤ a) : 0 ≤ realVec a := fun i ↦ by simpa using ha i

theorem pay_nn (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ pay a x :=
  dotProduct_nonneg_of_nonneg (cast_nn ha) hx

theorem pay_mono (ha : 0 ≤ a) {y : ι → ℝ} (h : x ≤ y) : pay a x ≤ pay a y :=
  sub_nonneg.mp (by rw [← map_sub]; exact pay_nn ha (sub_nonneg.mpr h))

theorem dot_zero (ha : 0 ≤ a) (hx : 0 ≤ x) (he : pay a x = 0) (i : ι) :
    a i = 0 ∨ x i = 0 := by
  have e := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset ι)) ↦ mul_nonneg (show 0 ≤ realVec a j from cast_nn ha j)
      (show 0 ≤ x j from hx j))).mp he i (mem_univ _)
  simpa using e

theorem pay_zero_of_subset (ha : 0 ≤ a) (hx : 0 ≤ x) (he : pay a x = 0)
    {y : ι → ℝ} (hs : support y ⊆ support x) : pay a y = 0 := by
  apply sum_eq_zero
  intro i _
  rcases dot_zero ha hx he i with e|e
  · simp [e]
  · have hy : y i = 0 := by by_contra h; exact hs h e
    simp [hy]

/-- Integer Farkas on a coordinate face, including the zero subspace. -/
theorem pay_nonneg_row (hv : UnitSpace V) (ha : Price V (pay a)) :
    ∃ b : ι → ℤ, 0 ≤ b ∧ ∀ x ∈ V, pay b x = pay a x := by
  obtain ⟨r,hr,he⟩ := nonneg_dual _ ha
  have hi : IntegralOn V r := by
    intro q hq
    rw [he _ hq, pay_cast]
    exact ⟨_,rfl⟩
  obtain ⟨b,hb,hbe,_⟩ := integralSignedMinimum hv hi (x := 0) le_rfl
  exact ⟨b, nonneg_of_conforms hr hb, fun x hx ↦ (hbe x hx).trans (he _ hx)⟩

/-- Repeat each coordinate as many times as prescribed by its coefficient. -/
theorem copies (ha : 0 ≤ a) :
    ∃ (κ : Type) (_ : Fintype κ) (X : κ → ι), ∀ q : ι → ℤ, ∑ i, q (X i) = a ⬝ᵥ q := by
  refine ⟨Σ i, Fin (a i).toNat, inferInstance, Sigma.fst, fun q ↦ ?_⟩
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp [Int.toNat_of_nonneg (show 0 ≤ a i from ha i)]

variable [Fintype κ]

def markRow (X : κ → ι) (J : Finset κ) : ι → ℤ := ∑ i ∈ J, Pi.single (X i) 1

omit [Fintype ι] [Fintype κ] in
theorem markRow_nn (X : κ → ι) (J : Finset κ) : 0 ≤ markRow X J := by
  exact sum_nonneg fun i _ ↦ Pi.single_nonneg.mpr (by norm_num)

omit [Fintype κ] in
theorem markRow_dot (X : κ → ι) (J : Finset κ) (q : ι → ℤ) :
    markRow X J ⬝ᵥ q = ∑ i ∈ J, q (X i) := by
  simp [markRow, sum_dotProduct, single_dotProduct]

theorem markRow_card (hv : UnitSpace V) (hq : Circuit V q) (hp : 0 ≤ q)
    (X : κ → ι) (J : Finset κ) :
    markRow X J ⬝ᵥ q = ((indices X q ∩ J).card : ℤ) := by
  rw [markRow_dot, ← sum_subset (inter_subset_right (s₁ := indices X q) (s₂ := J))
    (fun i hi hn ↦ not_ne_iff.mp fun h ↦ hn (mem_inter.mpr ⟨mem_indices.mpr h,hi⟩))]
  have h (i) (hi : i ∈ indices X q ∩ J) : q (X i) = 1 :=
    (Marked.binary hv hq hp _).resolve_left (mem_indices.mp (mem_inter.mp hi).1)
  rw [sum_congr rfl h]
  simp

/-- Positive and negative parts simultaneously give the signed evaluation
and its weighted absolute cost. -/
theorem parts (a : ι → ℤ) :
    ∃ P Q : ι → ℤ, 0 ≤ P ∧ 0 ≤ Q ∧
      (∀ y, pay P y - pay Q y = pay a y) ∧
      ∀ y, pay P y + pay Q y = cost (realVec a) y := by
  let P := fun i ↦ max (a i) 0
  let Q := fun i ↦ max (-a i) 0
  have h (i : ι) : P i - Q i = a i ∧ P i + Q i = |a i| := by
    unfold P Q
    rcases le_total 0 (a i) with hi|hi
    · rw [abs_of_nonneg hi]; omega
    · rw [abs_of_nonpos hi]; omega
  refine ⟨P,Q,fun i ↦ le_max_right _ _,fun i ↦ le_max_right _ _,?_,?_⟩
  · intro y
    have e : realVec P - realVec Q = realVec a := by
      ext i
      simp only [Pi.sub_apply, realVec_apply]
      exact_mod_cast (h i).1
    change realVec P ⬝ᵥ y - realVec Q ⬝ᵥ y = realVec a ⬝ᵥ y
    rw [← sub_dotProduct, e]
  · intro y
    change realVec P ⬝ᵥ y + realVec Q ⬝ᵥ y = _
    rw [← add_dotProduct]
    apply sum_congr rfl
    intro i _
    have e : (realVec P + realVec Q) i = |realVec a i| := by
      simp only [Pi.add_apply, realVec_apply]
      exact_mod_cast (h i).2
    rw [e]

end GroupOptimization.TrimodularIP.Negative
