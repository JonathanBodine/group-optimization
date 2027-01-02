import TrimodularIP.Linkage.Four

/-! # Endpoints of bounded edges on a fiber with no multisite rays -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


theorem Turn.next (hd : Turn D I x d) (hx : 0 ≤ realMat D *ᵥ x)
    (hb : ¬ 0 ≤ realMat D *ᵥ d) :
    ∃ a : ℝ, 0 < a ∧ 0 ≤ realMat D *ᵥ (x + a • d) ∧ Corner D I (x + a • d) := by
  let S := univ.filter fun i ↦ position D i d < 0
  have hs : S.Nonempty := by
    by_contra hn
    exact hb fun i ↦ le_of_not_gt (fun he ↦ hn ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun i ↦ position D i x / -position D i d) hs
  have hi' := (mem_filter.mp hi).2
  let a := position D i x / -position D i d
  have hix : 0 < position D i x := lt_of_le_of_ne (hx i)
    (fun h ↦ hi'.not_ge (hd.tangent i h.symm))
  have ha : 0 < a := div_pos hix (neg_pos.mpr hi')
  refine ⟨a,ha,fun j ↦ ?_,fun y hy hz ↦ ?_⟩
  · change 0 ≤ position D j _
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hj : position D j d < 0
    · have he : a ≤ position D j x / -position D j d :=
        hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
      linarith [(le_div_iff₀ (neg_pos.mpr hj)).mp he]
    exact add_nonneg (hx j) (mul_nonneg ha.le (le_of_not_gt hj))
  obtain ⟨t,rfl⟩ := hd.line _ hy (fun j hj hj' ↦ hz _ (by simp [hj,hj']))
  have he : a * -position D i d = position D i x := div_mul_cancel₀ _ (neg_pos.mpr hi').ne'
  have ht := hz i (by rw [map_add,map_smul,smul_eq_mul];linarith)
  rw [map_smul,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right hi'.ne,zero_smul]

theorem Corner.lift (hc : Corner D I z) (h : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ fiber D I {i}) (hb : Below D x z) :
    x ∈ Lifts D I i := by
  apply Pivot.lift h hi _ hx
  refine ⟨by rw [position_apply,hx.2 _ hi];simp [bit],fun y hy hzero ↦ ?_⟩
  refine hc y (mem_kernel.mpr ?_) (fun j hj ↦ hy _ (hb _ hj))
  intro j hj
  by_cases he : j = i
  · subst j;exact hzero
  exact hy j (by rw [position_apply,hx.2 _ hj];simp [bit,he])

variable [Fintype τ]

theorem Corner.decompose (hc : Corner D I z) (h : LocalData D F γ I)
    (hp : ∀ t, p t ∈ I) (hi : Injective p) (hn : NoMulti D I (univ.image p))
    (hz : z ∈ fiber D I (univ.image p)) :
    ∃ u, LiftFamily D I p u ∧ ∑ t, u t = z := by
  have hs : univ.image p ⊆ I := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hp t
  obtain ⟨y,hy,u,hu,he⟩ := (minkowski h hs hn).mp hz
  rw [sum_image hi.injOn] at he
  have hx (t) := hull_subset h _ (hu _ (mem_image_of_mem p (mem_univ t)))
  let v := fun t ↦ u (p t)
  have hv : 0 ≤ realMat D *ᵥ ∑ t, v t := by
    rw [mulVec_sum]
    exact Finset.sum_nonneg fun t _ ↦ (hx t).1
  have he' : y + ∑ t, v t = z := he
  have hy' : y = 0 := hc y
    (mem_kernel.mpr fun i hi ↦ by rw [hy.2 i hi];simp [bit])
    (he' ▸ below_add hy.1 hv)
  rw [hy',zero_add] at he'
  refine ⟨v,⟨hp,hi,fun t ↦ hc.lift h (hp t) (hx t) ?_⟩,he'⟩
  intro j hj
  rw [← he',map_sum] at hj
  exact (sum_eq_zero_iff_of_nonneg (fun t _ ↦ show 0 ≤ position D j (v t) from (hx t).1 j)).mp
    hj t (mem_univ _)

end GroupOptimization.TrimodularIP.Linkage
