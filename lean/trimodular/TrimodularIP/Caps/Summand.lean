import TrimodularIP.Caps.RemovalRay
import TrimodularIP.Sites.AnchorGrid

/-! # The unique dual summand which changes from tight to loose (Claim 7.E) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}


omit [Fintype κ] in
theorem pairExpansion (h : LocalData D F γ I) (hne : i ≠ j)
    (hp : Dominant D I (centered F r) {i,j}) :
    ∃ B : ι → ℤ, 0 ≤ B ∧ ∀ x,
      ∑ k, (B k:ℝ) * position D k x =
        centered F r x + wt D I x / 3 - position D i x - position D j x := by
  let P := centered F r + (1/3:ℝ) • wt D I - position D i - position D j
  have eq (x) : P x = centered F r x + wt D I x / 3 - position D i x - position D j x := by
    simp only [P,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
  have hint (a : Fin n → ℤ) (_ : footprint D I a ⊆ I) : ∃ z : ℤ, P (realVec a) = (z:ℝ) := by
    obtain ⟨z,hz⟩ := center_residue h r a
    refine ⟨z + (∑ k ∈ I, (D *ᵥ a) k) - (D *ᵥ a) i - (D *ᵥ a) j,?_⟩
    rw [eq,hz,wt_int,position_apply,position_apply,← realVec_mulVec]
    simp only [realVec_apply,Int.cast_sub,Int.cast_add,Int.cast_sum];ring
  have hnn (a : Fin n → ℤ) (ha : PositionRay D a) (_ : footprint D I a ⊆ I) :
      0 ≤ P (realVec a) := by
    have hh := hp _ ha.nonneg
    rw [score,sum_pair hne] at hh
    rw [eq,wt_eval,position_apply,position_apply]
    linarith only [hh]
  obtain ⟨B,hb,he⟩ := dual_face h hint hnn
  refine ⟨B,hb,fun x ↦ ?_⟩
  rw [← eq,← he x (by simp [mem_kernel])]
  rfl

omit [Fintype κ] in
theorem activeSummand (h : LocalData D F γ I) (hq : PositionRay D q)
    {B : ι → ℤ} (hb : 0 ≤ B) (he : ∑ k, (B k:ℝ) * position D k (realVec q) = 1) :
    ∃ k, position D k (realVec q) = 1 ∧ B k = 1 ∧
    ∀ x, (∀ j, position D j (realVec q) = 0 → 0 ≤ position D j x) →
      position D k x ≤ ∑ j, (B j:ℝ) * position D j x := by
  have hbn (j : ι) : 0 ≤ (B j:ℝ) := by exact_mod_cast (show 0 ≤ B j from hb j)
  have nn (j : ι) (_ : j ∈ (univ : Finset ι)) :
      0 ≤ (B j:ℝ) * position D j (realVec q) := mul_nonneg (hbn j) (hq.nonneg j)
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have hk' := (position_bit h.rows hq k).resolve_left (fun e ↦ hk (by rw [e,mul_zero]))
  have hle := (single_le_sum nn (mem_univ k)).trans_eq he
  rw [hk',mul_one] at hk hle
  have hbk : B k = 1 := by
    have hn : B k ≠ 0 := by exact_mod_cast hk
    have hle' : B k ≤ 1 := by exact_mod_cast hle
    have hnn : 0 ≤ B k := hb _
    omega
  rw [← add_sum_erase _ _ (mem_univ k),hk',hbk,Int.cast_one,mul_one,add_eq_left] at he
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i (mem_univ i))).mp he
  refine ⟨k,hk',hbk,fun x hx ↦ ?_⟩
  rw [← add_sum_erase _ _ (mem_univ k),hbk,Int.cast_one,one_mul]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  rcases mul_eq_zero.mp (hz j hj) with e|e
  · rw [e,zero_mul]
  exact mul_nonneg (hbn j) (hx j e)

omit [Fintype κ] in
theorem RemovalRay.summand (A : RemovalRay D F I T r q) (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (hp : Dominant D I (centered F r) {i,j}) :
    ∃ k, position D k (realVec q) = 1 ∧
    ∀ x, (∀ j, position D j (realVec q) = 0 → 0 ≤ position D j x) →
      position D k x ≤ centered F r x + wt D I x / 3 - position D i x - position D j x := by
  obtain ⟨B,hb,he⟩ := pairExpansion h hne hp
  obtain ⟨k,hk,_,hk'⟩ := activeSummand h A.ray hb (by
    rw [he,A.one,wt_eval,sum_eq_zero (mem_kernel.mp A.kernel),position_apply,position_apply,
      mem_kernel.mp A.kernel _ hi,mem_kernel.mp A.kernel _ hj]
    norm_num)
  exact ⟨k,hk,fun x hx ↦ (hk' _ hx).trans_eq (he _)⟩

end GroupOptimization.TrimodularIP.Caps
