import TrimodularIP.Linkage.Multi

/-! # Primitive rays and incident directions at a single lift -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {v e : Fin n → ℝ}

theorem pivot_ray (h : MassRows D F γ) (hr : PositionRay D r)
    (hi : position D i (realVec r) = 1) : Pivot D (realVec r) i := by
  refine ⟨hi,fun y hz hy ↦ ?_⟩
  apply h.rounding.injective
  rw [mulVec_zero]
  apply elementary_zero (i := i) hr.1.elementary ⟨y,rfl⟩ _ _ hy
  · intro j hj he
    exact hj (hz j (by rw [position_apply,← realVec_mulVec]; exact he))
  rw [realVec_mulVec]
  exact fun he ↦ one_ne_zero (hi.symm.trans he)

theorem pivot_lift (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i) :
    Pivot D x i := by
  obtain ⟨r,hr,rfl⟩ := hx
  exact pivot_ray h.rows hr.1 (by rw [position_apply,(lift_mem h hr).2 i hi]; simp [bit])

theorem Pivot.ray (h : MassRows D F γ) (hx : Pivot D x i) (hn : 0 ≤ realMat D *ᵥ x) :
    ∃ r, PositionRay D r ∧ realVec r = x := by
  obtain ⟨r,rfl⟩ := hx.integral h
  have he : (D *ᵥ r) i = 1 := by
    have he := hx.1
    rwa [position_apply,← realVec_mulVec,realVec_apply,Int.cast_eq_one] at he
  refine ⟨r,⟨circuitOfZeroRows ⟨_,(realVec_mulVec D r).symm⟩ he ?_,?_⟩,rfl⟩
  · rintro _ ⟨y,rfl⟩ hy hz
    have hzero := hx.2 y (fun j hj ↦ hz _ (by
      rw [position_apply,← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at hj
      exact hj)) hy
    simp [hzero]
  intro j
  have hj := hn j
  rw [← realVec_mulVec] at hj
  simpa using hj

theorem Pivot.lift (h : LocalData D F γ I) (hi : i ∈ I) (hx : Pivot D x i)
    (hn : x ∈ fiber D I {i}) : x ∈ Lifts D I i := by
  obtain ⟨r,hr,rfl⟩ := hx.ray h.rows hn.1
  exact ⟨r,⟨hr,(ray_fiber h hr (singleton_subset_iff.mpr hi)).mp hn⟩,rfl⟩

/-- An edge of the fiber with the indicated site held fixed. -/
structure Incident (D : Matrix ι (Fin n) ℤ) (i : ι) (x d : Fin n → ℝ) : Prop where
  pivot : Pivot D x i
  kernel : position D i d = 0
  line : ∀ y, position D i y = 0 →
    (∀ j, position D j x = 0 → position D j d = 0 → position D j y = 0) →
    ∃ t : ℝ, y = t • d

omit [Fintype ι] in
theorem Incident.step (h : Incident D i x d) (hj : position D j d = 1) : Pivot D d j := by
  refine ⟨hj,fun y hz hy ↦ ?_⟩
  obtain ⟨t,rfl⟩ := h.line y (hz _ h.kernel) fun k _ hk ↦ hz _ hk
  simp [hj] at hy
  simp [hy]

omit [Fintype ι] in
theorem Incident.cancel (h : Incident D i x d)
    (hz : position D j (x + d) = 0) (hn : position D j d ≠ 0) : Pivot D (x + d) i := by
  refine ⟨by simp [h.pivot.1,h.kernel],fun y hy he ↦ ?_⟩
  obtain ⟨t,rfl⟩ := h.line y he fun k hk hd ↦ hy k (by simp [hk,hd])
  have ht := hy j hz
  rw [map_smul,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right hn,zero_smul]

omit [Fintype ι] in
theorem Incident.neg (h : Incident D i x d) : Incident D i x (-d) := by
  refine ⟨h.pivot,by simp [h.kernel],fun y hy hz ↦ ?_⟩
  obtain ⟨t,rfl⟩ := h.line y hy fun k hk hd ↦ hz k hk (by simp [hd])
  exact ⟨-t,by simp⟩

end GroupOptimization.TrimodularIP.Linkage
