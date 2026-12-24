import TrimodularIP.Linkage.Generic

/-! # Exposing a multisite ray against every collection of unit lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

theorem expose (h : LocalData D F γ I) (hr : PositionRay D r)
    (hs : 2 ≤ (footprint D I r).card) :
    ∃ c : Form n, Generic D c ∧ Increasing D c ∧ c (realVec r) < 1 ∧
      ∀ i, ∀ x ∈ Lifts D I i, 1 ≤ c x := by
  let A := univ.filter (fun i ↦ (D *ᵥ r) i = 0)
  let f := ∑ i ∈ A, position D i
  have hx : f (realVec r) < 1 := by
    simp only [f,LinearMap.sum_apply,position_apply,← realVec_mulVec]
    rw [sum_eq_zero (fun i hi ↦ by simp [(mem_filter.mp hi).2])]
    norm_num
  obtain ⟨c,hc,hx',hg⟩ := makeGeneric h.rows f _ hx
  refine ⟨c,hg,fun x hy ↦ le_trans ?_ (hc x hy),hx',?_⟩
  · unfold f
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hy i
  rintro i _ ⟨q,hq,rfl⟩
  have hsub : ¬ support (realVec (D *ᵥ q)) ⊆ support (realVec (D *ᵥ r)) := by
    intro hsub
    have he := hr.1.elementary.minimal _ hq.1.1.elementary.mem hq.1.1.elementary.ne hsub
    have heq : footprint D I q = footprint D I r := by
      ext j
      have he' : j ∈ support (realVec (D *ᵥ q)) ↔ j ∈ support (realVec (D *ᵥ r)) := by rw [he]
      simp [mem_footprint] at he' ⊢
      exact fun _ ↦ he'
    rw [← heq,hq.2,card_singleton] at hs
    omega
  obtain ⟨j,hj,hne⟩ := Set.not_subset.mp hsub
  have hj' : (D *ᵥ q) j = 1 := (hq.1.binary h.rows.tu j).resolve_left (by simpa using hj)
  have hjA : j ∈ A := mem_filter.mpr ⟨mem_univ _,by simpa using hne⟩
  apply le_trans _ (hc _ hq.1.nonneg)
  unfold f
  rw [LinearMap.sum_apply]
  have e : position D j (realVec q) = 1 := by rw [position_apply,← realVec_mulVec];simp [hj']
  exact e.ge.trans (single_le_sum (f := fun k ↦ position D k (realVec q))
    (fun k _ ↦ hq.1.nonneg k) hjA)

end GroupOptimization.TrimodularIP.Linkage
