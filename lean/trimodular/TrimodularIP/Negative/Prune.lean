import TrimodularIP.Negative.Counts

/-!
# Deleting positions on a support face

This is the instance of Lemma 8.3 used for negative gains. Each listed
entry has zero evaluation under the integral test form. Thus we may
choose an integral box minimizer and remove entries on which its negative
part is positive. On surviving entries both parts vanish.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- The cost of the negative part of the box minimizer is paid by c. -/
theorem cheap_negative (hv : UnitSpace V) (hx : x ∈ V) (hn : 0 ≤ x)
    (hc : Price V c) (hs : Price V (pay a + c)) :
    ∃ P Q : ι → ℤ, 0 ≤ P ∧ 0 ≤ Q ∧
      (∀ y ∈ V, pay P y - pay Q y = pay a y) ∧ pay Q x ≤ c x := by
  obtain ⟨z,w,hz,hl,hu,he,_,hcost,_⟩ := integralBoxDuality hv (integral_row V a) hn
  obtain ⟨P,Q,hP,hQ,hd,hsum⟩ := parts w
  have hPQ (y) (hy : y ∈ V) : pay P y - pay Q y = pay a y := (hd y).trans (he y hy)
  refine ⟨P,Q,hP,hQ,hPQ,?_⟩
  have h1 := hc _ (V.add_mem hz hx) (neg_le_iff_add_nonneg.mp hl)
  have h2 := hs _ (V.sub_mem hx hz) (sub_nonneg.mpr hu)
  rw [map_add] at h1
  rw [LinearMap.add_apply, map_sub, map_sub] at h2
  have h3 : pay P x + pay Q x = pay a z := (hsum x).trans hcost
  linarith [hPQ x hx]

/-- At most three fifths of the entries are lost. The vanishing statement
holds on every point of the resulting support subspace. -/
theorem prune (hv : UnitSpace V) (hc : Price V c) (hs : Price V (pay a + c))
    (A : Finset τ) (r : τ → ι → ℤ) (hr : ∀ i ∈ A, realVec (r i) ∈ V)
    (hp : ∀ i ∈ A, 0 ≤ r i) (he : ∀ i ∈ A, pay a (realVec (r i)) = 0)
    (hbudget : ∀ i ∈ A, c (realVec (r i)) ≤ 3/5) :
    ∃ B ⊆ A, (2/5 : ℝ) * A.card ≤ B.card ∧
      ∀ y ∈ V, support y ⊆ support (∑ i ∈ B, realVec (r i)) → pay a y = 0 := by
  let x := ∑ i ∈ A, realVec (r i)
  have hx : x ∈ V := V.sum_mem hr
  have hn : 0 ≤ x := sum_nonneg fun i hi ↦ cast_nn (hp i hi)
  obtain ⟨P,Q,hP,hQ,hd,hcost⟩ := cheap_negative hv hx hn hc hs
  let B := A.filter fun i ↦ Q ⬝ᵥ r i = 0
  have hB : B ⊆ A := filter_subset _ _
  refine ⟨B,hB,?_,?_⟩
  · have hsum : (A.card : ℝ) ≤ (B.card : ℝ) + pay Q x := by
      have hB' : (B.card : ℝ) = ∑ i ∈ A, if Q ⬝ᵥ r i = 0 then (1 : ℝ) else 0 := by
        rw [← sum_filter]
        simp [B]
      rw [hB', show pay Q x = ∑ i ∈ A, pay Q (realVec (r i)) from map_sum _ _ _,
        ← sum_add_distrib]
      have he' : (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by simp
      rw [he']
      apply sum_le_sum
      intro i hi
      have h : 0 ≤ Q ⬝ᵥ r i := dotProduct_nonneg_of_nonneg hQ (hp i hi)
      rw [pay_cast]
      split
      · rename_i hi'; simp [hi']
      · rw [zero_add]
        exact_mod_cast (show 1 ≤ Q ⬝ᵥ r i by omega)
    have hcx : c x ≤ (A.card : ℝ) * (3/5) := by
      simpa [x] using (sum_le_sum hbudget)
    linarith
  intro y hy hsub
  have hn' : 0 ≤ ∑ i ∈ B, realVec (r i) :=
    sum_nonneg fun i hi ↦ cast_nn (hp i (hB hi))
  have hQ0 : pay Q (∑ i ∈ B, realVec (r i)) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i hi ↦ by rw [pay_cast, (mem_filter.mp hi).2, Int.cast_zero]
  have hP0 : pay P (∑ i ∈ B, realVec (r i)) = 0 := by
    rw [← sub_zero (pay P _), ← hQ0, hd _ (V.sum_mem (fun i hi ↦ hr i (hB hi))), map_sum,hQ0]
    exact sum_eq_zero fun i hi ↦ he i (hB hi)
  rw [← hd y hy, pay_zero_of_subset hP hn' hP0 hsub,
    pay_zero_of_subset hQ hn' hQ0 hsub, sub_zero]

end GroupOptimization.TrimodularIP.Negative
