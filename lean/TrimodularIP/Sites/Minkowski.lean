import TrimodularIP.Sites.Fibers

/-! # Claim 5.A, Minkowski sum of the lift hulls and recession cone

Group any real ray decomposition by its site footprint. This gives the
formula for every set supporting no multisite ray, without first proving
integrality of vertices of the fiber.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

theorem rays_over (h : LocalData D F γ I) (hx : x ∈ fiber D I S) :
    ∃ (k : ℕ) (r : Fin k → Fin n → ℤ) (w : Fin k → ℝ),
      (∀ l, PositionRay D (r l) ∧ 0 < w l ∧ footprint D I (r l) ⊆ S) ∧
      (∑ l, w l • realVec (r l)) = x ∧
      ∀ i ∈ I, (∑ l, if i ∈ footprint D I (r l) then w l else 0) = bit S i := by
  obtain ⟨k,r,w,_,hr,he⟩ := decomposePositionReal h.rows.rounding hx.1
  have hs (i) (hi : i ∈ I) :
      (∑ l, if i ∈ footprint D I (r l) then w l else 0) = bit S i := by
    rw [← hx.2 i hi,← he,mulVec_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro l _
    rw [mulVec_smul,Pi.smul_apply,reading_bit h (hr l).1 hi]
    simp [bit]
  refine ⟨k,r,w,fun l ↦ ⟨(hr l).1,(hr l).2,?_⟩,he,hs⟩
  intro i hi
  by_contra hn
  have hz := hs i (mem_footprint.mp hi).1
  rw [show bit S i = 0 from ite_eq_right hn] at hz
  have hnn (j : Fin k) (_ : j ∈ univ) :
      0 ≤ if i ∈ footprint D I (r j) then w j else 0 := by split;exact (hr j).2.le;exact le_rfl
  have := (sum_eq_zero_iff_of_nonneg hnn).mp hz l (mem_univ l)
  rw [ite_eq_left hi] at this
  exact (hr l).2.ne this.symm

theorem classify_ray (h : NoMulti D I S) (hr : PositionRay D r)
    (hs : footprint D I r ⊆ S) :
    footprint D I r = ∅ ∨ ∃ i ∈ S, footprint D I r = {i} := by
  by_cases he : footprint D I r = ∅
  · exact .inl he
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (footprint D I r).card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have := h r hr hs
    omega)
  exact .inr ⟨i,hs (hi ▸ mem_singleton_self _),hi⟩

theorem combine (h : LocalData D F γ I) (hy : y ∈ fiber D I ∅)
    {u : ι → Fin n → ℝ} (hu : ∀ i ∈ S, u i ∈ convexHull ℝ (Lifts D I i)) :
    y + ∑ i ∈ S, u i ∈ fiber D I S := by
  have he (i) (hi : i ∈ S) := hull_subset h i (hu i hi)
  constructor
  · rw [mulVec_add,mulVec_sum]
    exact add_nonneg hy.1 (sum_nonneg fun i hi ↦ (he i hi).1)
  intro j hj
  rw [mulVec_add,mulVec_sum,Pi.add_apply,Finset.sum_apply,hy.2 j hj,
    sum_congr rfl (fun i hi ↦ (he i hi).2 j hj)]
  simp [bit]

theorem minkowski (h : LocalData D F γ I) (hs : S ⊆ I) (hm : NoMulti D I S) :
    x ∈ fiber D I S ↔ ∃ y ∈ fiber D I ∅, ∃ u : ι → Fin n → ℝ,
      (∀ i ∈ S, u i ∈ convexHull ℝ (Lifts D I i)) ∧ y + ∑ i ∈ S, u i = x := by
  refine ⟨fun hx ↦ ?_,fun ⟨_,hy,_,hu,he⟩ ↦ he ▸ combine h hy hu⟩
  obtain ⟨k,r,w,hr,he,hb⟩ := rays_over h hx
  let B := fun l ↦ footprint D I (r l)
  let z := fun l ↦ w l • realVec (r l)
  let T := fun A : Finset ι ↦ univ.filter fun l ↦ B l = A
  refine ⟨∑ l ∈ T ∅, z l,?_,fun i ↦ ∑ l ∈ T {i}, z l,?_,?_⟩
  · constructor
    · rw [mulVec_sum]
      exact sum_nonneg fun l _ ↦ by
        rw [show z l = w l • realVec (r l) from rfl,mulVec_smul]
        exact smul_nonneg (hr l).2.1.le (hr l).1.nonneg
    intro i hi
    rw [mulVec_sum,Finset.sum_apply,show bit ∅ i = 0 by simp [bit]]
    apply sum_eq_zero
    intro l hl
    have hz : footprint D I (r l) = ∅ := (mem_filter.mp hl).2
    simp [z,mulVec_smul,reading_bit h (hr l).1 hi,hz,bit]
  · intro i hi
    apply (convex_convexHull ℝ (Lifts D I i)).sum_mem (w := w) (z := fun l ↦ realVec (r l))
      (fun l _ ↦ (hr l).2.1.le)
    · rw [show T {i} = univ.filter (fun l ↦ B l = {i}) from rfl,sum_filter,
        ← show bit S i = 1 from ite_eq_left hi,← hb i (hs hi)]
      apply sum_congr rfl
      intro l _
      change (if B l = {i} then w l else 0) = if i ∈ B l then w l else 0
      rcases classify_ray hm (hr l).1 (hr l).2.2 with hz|⟨j,_,hz⟩ <;>
        simp [B,hz,eq_comm]
    exact fun l hl ↦ subset_convexHull ℝ _ ⟨r l,⟨(hr l).1,(mem_filter.mp hl).2⟩,rfl⟩
  · simp only [T,sum_filter]
    rw [sum_comm (s := S),← sum_add_distrib,← he]
    apply sum_congr rfl
    intro l _
    rcases classify_ray hm (hr l).1 (hr l).2.2 with hz|⟨j,hj,hz⟩
    · simp [B,hz,z]
    simp [B,hz,hj,z]

theorem small_fibers (h : LocalData D F γ I) (hn : NoTwo D I) (hs : S ⊆ I)
    (hcard : S.card ≤ 3) (hu : ¬ Marked D I S) :
    x ∈ fiber D I S ↔ ∃ y ∈ fiber D I ∅, ∃ u : ι → Fin n → ℝ,
      (∀ i ∈ S, u i ∈ convexHull ℝ (Lifts D I i)) ∧ y + ∑ i ∈ S, u i = x :=
  minkowski h hs (small hn hcard hu)

end Projection
end GroupOptimization.TrimodularIP.Sites
