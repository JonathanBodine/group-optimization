import TrimodularIP.Linkage.Extrude

/-! # A bounded edge and a recession ray with disjoint support are joint -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem ray_pivot (h : LocalData D F γ I) (hr : PositionRay D r)
    (hk : centered F k (realVec r) = -1) : ∃ i, Pivot D (realVec r) i := by
  have hn : realMat D *ᵥ realVec r ≠ 0 := by
    intro hn
    have he := h.rows.rounding.injective (show realMat D *ᵥ realVec r = realMat D *ᵥ 0 by
      rw [mulVec_zero,hn])
    simp [he] at hk
  obtain ⟨i,hi⟩ := exists_coord hn
  exact ⟨i,pivot_ray h.rows hr ((position_bit h.rows hr i).resolve_left hi)⟩

theorem Turn.midpoint (ht : Turn D I x d) (hx : x ∈ fiber D I S)
    (hb : ¬ 0 ≤ realMat D *ᵥ d) :
    ∃ z ∈ fiber D I S, CompactSupport D I z ∧
      ∀ j, position D j z = 0 ↔ position D j x = 0 ∧ position D j d = 0 := by
  obtain ⟨t,ht',hy,_⟩ := ht.next hx.1 hb
  let z := x + (t/2) • d
  have val (j) : position D j z = position D j x + t/2 * position D j d := by simp [z]
  have pos (j) : 0 ≤ position D j x ∧ 0 ≤ position D j x + t * position D j d := by
    refine ⟨hx.1 j,?_⟩
    simpa only [map_add,map_smul,smul_eq_mul] using
      (show 0 ≤ position D j (x + t • d) from hy j)
  have hz (j) : position D j z = 0 ↔ position D j x = 0 ∧ position D j d = 0 := by
    rw [val]
    constructor
    · intro he
      exact ⟨by linarith [pos j],(mul_eq_zero.mp (show t * position D j d = 0 by
        linarith [pos j])).resolve_left ht'.ne'⟩
    rintro ⟨ha,hb⟩
    simp [ha,hb]
  refine ⟨z,⟨fun j ↦ show 0 ≤ position D j z by linarith [pos j,val j],fun j hj ↦ ?_⟩,
    fun y hy hsub ↦ ?_,hz⟩
  · change position D j z = _
    rw [val,position_apply,position_apply,mem_kernel.mp ht.kernel j hj,mul_zero,add_zero,hx.2 j hj]
  obtain ⟨a,rfl⟩ := ht.line _ hy.1 (fun j hj hj' ↦ hsub j ((hz j).mpr ⟨hj,hj'⟩))
  obtain ⟨j,_,hj⟩ := ht.active
  have ha : 0 ≤ a := by simpa [hj] using (show 0 ≤ position D j (a • d) from hy.2 j)
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_smul]
  exfalso
  apply hb
  intro j
  have h' : 0 ≤ position D j (a • d) := hy.2 j
  rw [map_smul,smul_eq_mul] at h'
  exact nonneg_of_mul_nonneg_right h' he

theorem Turn.ray_joint (ht : Turn D I x d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ fiber D I {i}) (hb : ¬ 0 ≤ realMat D *ᵥ d)
    (hr : Recedes D (Projection.kernel D I) e) (hp : Pivot D e a)
    (ha : AvoidAll D I {i} e) : Joint D ![d,e] := by
  obtain ⟨z,hz,hc,he⟩ := ht.midpoint hx hb
  obtain ⟨c,H⟩ := fiber_prism h (singleton_subset_iff.mpr hi)
    (fun _ _ hs ↦ (card_le_card hs).trans (by simp)) hz hc hr hp ha
  obtain ⟨j,hj,hj'⟩ := ht.active
  have hje : position D j e = 0 := by
    by_contra hn
    exact one_ne_zero (hj'.symm.trans ((he j).mp (H.avoids j hn)).2)
  have had := ((he a).mp (H.avoids a (ne_zero_of_eq_one hp.1))).2
  refine ⟨![j,a],?_,?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [hj',hje,had,hp.1]
  intro y hzero hpy
  have hy : y ∈ Projection.kernel D I := mem_kernel.mpr fun u hu ↦ hzero u fun t ↦ by
    fin_cases t
    · exact mem_kernel.mp ht.kernel u hu
    exact mem_kernel.mp hr.1 u hu
  have hb' : Below D y (z+e) := by
    intro u hu
    rw [map_add] at hu
    have hv : position D u z = 0 := by
      linarith [show 0 ≤ position D u z from hz.1 u,show 0 ≤ position D u e from hr.2 u]
    apply hzero
    intro t
    fin_cases t
    · exact ((he u).mp hv).2
    exact (show position D u e = 0 by linarith)
  have hs := H.separate hy hb' (hpy 1)
  obtain ⟨b,rfl⟩ := ht.line _ hy fun i hi hi' ↦ hs i ((he i).mpr ⟨hi,hi'⟩)
  have hv : position D j (b • d) = 0 := hpy 0
  simp [hj'] at hv
  rw [hv,zero_smul]

end GroupOptimization.TrimodularIP.Linkage
