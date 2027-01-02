import TrimodularIP.Sites.CommonPoint

/-! # Global attainment and site display -/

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

theorem best_candidate (h : LocalData D F γ I) (hex : Excludes D F γ) (c : CommonPoint D F μ) :
    ∃ v q, Candidate D F γ v q ∧
      ∀ y t, Candidate D F γ y t → slack D F q μ ≤ slack D F t μ := by
  let P := fun k : ℤ ↦ ∃ v q, Candidate D F γ v q ∧ 234 * slack D F q μ = (k:ℝ)
  have h0 : ∀ k, P k → 0 ≤ k := by
    rintro k ⟨v,q,hq,hk⟩
    have ht : (0:ℝ) ≤ (k:ℝ) := by rw [← hk];exact mul_nonneg (by norm_num) (slack_nn hq.nonneg c.feasible)
    exact_mod_cast ht
  have he : ∃ k, P k := by
    obtain ⟨q,hq,_⟩ := admissible_candidate h.rows hex (total_admissible h)
    obtain ⟨k,hk⟩ := grid_sum c.grid q
    norm_num at hk
    exact ⟨k,0,q,hq,hk⟩
  obtain ⟨k,⟨v,q,hq,hk⟩,hmin⟩ := Int.exists_least_of_bdd (P := P) ⟨0,h0⟩ he
  refine ⟨v,q,hq,fun y t ht ↦ ?_⟩
  obtain ⟨j,hj⟩ := grid_sum c.grid t
  norm_num at hj
  have hle : (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hmin _ ⟨y,t,ht,hj⟩
  linarith

theorem Change.at_origin (c : Change D F D' F' v)
    (hm : MassRows D F γ) (hm' : MassRows D' F' γ') (hex : Excludes D F γ)
    (hq : Candidate D F γ v q) :
    ∃ b, Candidate D' F' γ' 0 b ∧ ∀ x, slack D' F' b x = slack D F q (c.point x) := by
  obtain ⟨t,ht,he⟩ := c.pull hq.nonneg
  have hv := origin_vertex hm'
  have hc := grid_three hm' (c.exclusion hm hm' hex) hv (origin_grid D' F')
  refine ⟨t,⟨hv,hc,ht,by rw [he,c.origin,hq.tight],fun r hr ↦ ?_⟩,he⟩
  obtain ⟨z,hz,hz'⟩ := (c.transfer hm hm' _).mp ⟨r,rfl,hr⟩
  rw [he,← hz]
  exact hq.target z hz'

theorem Change.global (c : Change D F D' F' v)
    (hm : MassRows D F γ) (hm' : MassRows D' F' γ') (hex : Excludes D F γ)
    (hμ : CommonPoint D F (c.point μ))
    (hq : Candidate D F γ v q)
    (hmin : ∀ y t, Candidate D F γ y t → slack D F q (c.point μ) ≤ slack D F t (c.point μ)) :
    ∃ I' : Finset ι', ∃ h' : LocalData D' F' γ' I', Global h' μ ∧
      wt D' I' μ = slack D F q (c.point μ) := by
  have hex' := c.exclusion hm hm' hex
  have hμ' := hμ.change c rfl
  obtain ⟨Y,he,hy,_⟩ := hμ'.scale hm'
  obtain ⟨I',h',hmin'⟩ := site_minimum hm' hex' hy
  obtain ⟨b,hb,hb'⟩ := c.at_origin hm hm' hex hq
  obtain ⟨H,hH,hH'⟩ := candidate_admissible hm' hb
  have hu : wt D' I' μ ≤ slack D F q (c.point μ) := by
    rw [← hb',hH',← total_eval]
    have ht := Int.cast_le (R := ℝ) |>.mpr (hmin' H hH)
    rw [← realVec_dot,← realVec_dot,he,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at ht
    linarith
  have hl (y t) (ht : Candidate D' F' γ' y t) :
      slack D F q (c.point μ) ≤ slack D' F' t μ := by
    obtain ⟨s,hs,hs'⟩ := c.candidate hm hm' hex ht
    exact (hmin _ s hs).trans_eq (hs' _)
  refine ⟨I',h',⟨hex',hμ'.interior,by simpa only [Grid,Int.cast_ofNat] using hμ'.grid,
    fun y t ht ↦ hu.trans (hl y t ht)⟩,hu.antisymm ?_⟩
  obtain ⟨s,hs,hs'⟩ := admissible_candidate hm' hex' (total_admissible h')
  rw [← total_eval,← hs']
  exact hl _ _ hs

theorem global_exists (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hμ : CommonPoint D F μ) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
      (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ) (γ' : Fin n → ℤ)
      (v : Fin n → ℝ) (c : Change D F D' F' v) (x : Fin n → ℝ)
      (I' : Finset ι') (h' : LocalData D' F' γ' I'),
      c.point x = μ ∧ Global h' x := by
  obtain ⟨v,q,hq,hmin⟩ := best_candidate h hex hμ
  obtain ⟨ι',κ',fi,fk,D',F',γ',hm',⟨c⟩⟩ := change_exists h.rows hex hq.vertex hq.chart
  obtain ⟨x,hx⟩ := c.onto μ
  subst μ
  obtain ⟨I',h',G,_⟩ := c.global h.rows hm' hex hμ hq hmin
  exact ⟨ι',κ',fi,fk,D',F',γ',v,c,x,I',h',rfl,G⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
