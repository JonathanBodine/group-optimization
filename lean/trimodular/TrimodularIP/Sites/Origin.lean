import TrimodularIP.Sites.NewChart

/-! # Tight sums at the origin and admissible heights -/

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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

omit [Fintype κ] in
theorem ray_exclusion (hm : MassRows D F γ) (hex : Excludes D F γ) :
    ∀ r, PositionRay D r → ¬TargetResidue γ r :=
  fun r hr ht ↦ hex r (target_ray_in_box hm.rounding hm.tu hr ht) ht

theorem admissible_candidate (hm : MassRows D F γ) (hex : Excludes D F γ)
    (hh : AdmissibleHeight D γ H) :
    ∃ q, Candidate D F γ 0 q ∧ ∀ x, slack D F q x = realVec H ⬝ᵥ x := by
  obtain ⟨a,ha⟩ := position_form hm.rounding H
  have hn : ∀ x ∈ columns D, 0 ≤ x → 0 ≤ realVec a ⬝ᵥ x := by
    rintro _ ⟨x,rfl⟩ hx
    rw [mulVecLin_apply,← pullback_eval,ha]
    exact hh.1 _ hx
  obtain ⟨b,hb,he⟩ := integral_nonneg_dual (UnitSpace.of_columns hm.tu).dual hn
  have hs (x) : slack D F (low κ b) x = realVec H ⬝ᵥ x := by
    rw [slack,low_beta,low_read,zero_sub,neg_neg,he _ (show realMat D *ᵥ x ∈ columns D
      from ⟨x,rfl⟩),← pullback_eval,ha]
  have hv := origin_vertex hm
  refine ⟨low κ b,⟨hv,grid_three hm hex hv (origin_grid D F),low_nn κ hb,
    by rw [hs,dotProduct_zero],fun r hr ↦ ?_⟩,hs⟩
  rw [hs,realVec_dot]
  obtain ⟨k,hk⟩ := dvd_add (hh.2 r) hr
  exact ⟨k,by exact_mod_cast (show H ⬝ᵥ r = 2 + 3*k by omega)⟩

omit [Fintype κ] [Fintype ι] in
theorem target_unique (hm : MassRows D F γ)
    (ht : ∀ r, TargetResidue γ r → TargetResidue H r) :
    ∀ z, (3:ℤ) ∣ H ⬝ᵥ z - γ ⬝ᵥ z := by
  obtain ⟨X,B,r,g⟩ := physical_exists hm
  have hr := g.origin
  have hr' := ht r hr
  intro z
  by_cases h2 : TargetResidue γ z
  · have h2' := ht z h2
    unfold TargetResidue at *
    omega
  by_cases h1 : TargetResidue γ (-z)
  · have h1' := ht _ h1
    unfold TargetResidue at *
    rw [dotProduct_neg] at h1 h1'
    omega
  have h0 := ht (r+z) (by
    unfold TargetResidue at *
    rw [dotProduct_neg] at h1
    rw [dotProduct_add]
    omega)
  unfold TargetResidue at *
  rw [dotProduct_neg] at h1
  rw [dotProduct_add] at h0
  omega

theorem candidate_admissible (hm : MassRows D F γ) (hq : Candidate D F γ 0 q) :
    ∃ H, AdmissibleHeight D γ H ∧ ∀ x, slack D F q x = realVec H ⬝ᵥ x := by
  have hb := hq.tight
  simp [slack,reading] at hb
  let b := fun i ↦ q (.inl i,false)
  have h0 (a) : realVec q a * rhs a = 0 := by
    have hn (a) : 0 ≤ realVec q a * rhs a := mul_nonneg
      (by simpa using (show 0 ≤ q a from hq.nonneg a)) (rhs_nonneg a)
    exact (sum_eq_zero_iff_of_nonneg (fun a _ ↦ hn a)).mp hb a (mem_univ a)
  have he : q = low κ b := by
    ext a
    have hz := h0 a
    rcases a with ⟨i|i,t⟩ <;> cases t <;> norm_num [rhs,low,b] at hz ⊢
    all_goals exact hz
  have hs (x) : slack D F q x = realVec (b ᵥ* D) ⬝ᵥ x := by
    rw [slack,hb,he,low_read,zero_sub,neg_neg,pullback_eval]
  refine ⟨_,⟨fun x hx ↦ ?_,target_unique hm (fun r hr ↦ ?_)⟩,hs⟩
  · rw [← hs,slack,hb]
    exact sub_nonneg.mpr (lower_only F hq.nonneg hb hx)
  obtain ⟨k,hk⟩ := hq.target r hr
  rw [hs,realVec_dot] at hk
  have e : (b ᵥ* D) ⬝ᵥ r = 2 + 3*k := by exact_mod_cast hk
  unfold TargetResidue
  omega

def total (D : Matrix ι (Fin n) ℤ) (I : Finset ι) := ∑ i ∈ I, D.row i

omit [Fintype ι] in
theorem total_eval (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x : Fin n → ℝ) :
    realVec (total D I) ⬝ᵥ x = wt D I x := by
  have he : realVec (total D I) = ∑ i ∈ I, (realMat D).row i := by
    ext j; simp [total,realMat]
  rw [he,sum_dotProduct,wt_eval]
  rfl

omit [Fintype κ] in
theorem total_admissible (h : LocalData D F γ I) : AdmissibleHeight D γ (total D I) := by
  constructor
  · intro x hx
    rw [total_eval,wt_eval]
    exact sum_nonneg fun i _ ↦ hx i
  intro r
  rw [display_eval (show total D I = ∑ i ∈ I, D.row i from rfl)]
  exact h.character r

def Minimizes (D : Matrix ι (Fin n) ℤ) (γ Y : Fin n → ℤ) (I : Finset ι) :=
  ∀ H, AdmissibleHeight D γ H → total D I ⬝ᵥ Y ≤ H ⬝ᵥ Y

omit [Fintype κ] in
theorem site_minimum (hm : MassRows D F γ) (hex : Excludes D F γ)
    {B : ℤ} (hy : ∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ B) :
    ∃ I, LocalData D F γ I ∧ Minimizes D γ Y I := by
  obtain ⟨⟨H,hH,hmin⟩,hdisp⟩ := minimizing_display hm.rounding hm.tu hy (ray_exclusion hm hex)
  obtain ⟨I,he,hl,_⟩ := hdisp H hH hmin
  subst H
  refine ⟨I,⟨hm,hl,fun r ↦ ?_⟩,hmin⟩
  rw [← display_eval (show total D I = ∑ i ∈ I, D.row i from rfl)]
  exact hH.2 r


end Projection
end GroupOptimization.TrimodularIP.Sites
