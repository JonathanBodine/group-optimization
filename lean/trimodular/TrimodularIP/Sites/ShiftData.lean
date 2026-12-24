import TrimodularIP.Sites.SiteChange

/-! # Local and global hypotheses on the zero face -/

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
theorem lift_from_half (hm : MassRows D F γ) (hi : i ∈ I)
    (hf : Feasible D F I (halfSite i)) :
    ∃ r, PositionRay D r ∧ (D *ᵥ r) i = 1 ∧ ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0 := by
  obtain ⟨x,hx,he⟩ := hf
  obtain ⟨k,r,w,_,hr,hx'⟩ := decomposePositionReal hm.rounding
    (show 0 ≤ realMat D *ᵥ x from fun i ↦ (hx.1 i).1)
  have hs (j) (hj : j ∈ I) :
      ∑ l, w l * ((D *ᵥ r l) j:ℝ) = halfSite i j := by
    rw [← he j hj,← hx',mulVec_sum,Finset.sum_apply]
    exact sum_congr rfl fun l _ ↦ by rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec];rfl
  obtain ⟨l,hl⟩ : ∃ l, (D *ᵥ r l) i = 1 := by
    by_contra! hn
    have hz (l) := ((hr l).1.binary hm.tu i).resolve_right (hn l)
    have ht := hs i hi
    simp [hz,half_here] at ht
  refine ⟨r l,(hr l).1,hl,fun j hj hn ↦ ?_⟩
  have ht := hs j hj
  rw [half_away hn] at ht
  have hz := (sum_eq_zero_iff_of_nonneg (fun l _ ↦ mul_nonneg (hr l).2.le
    (Int.cast_nonneg (R := ℝ) (show 0 ≤ (D *ᵥ r l) j from (hr l).1.2 j)))).mp ht l (mem_univ _)
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left (hr l).2.ne'

namespace SitesMap

variable (s : SitesMap D F D' F' v I I')
include s

theorem weight (x : Fin n → ℝ) : wt D' I' x = wt D I (s.point x) := by
  rw [wt_eval,wt_eval,Finset.sum_subtype I' (p := fun i ↦ i ∈ I') (fun _ ↦ Iff.rfl),
    Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)]
  exact (s.e.sum_comp (fun i : I' ↦ (realMat D' *ᵥ x) i.val)).symm.trans
    (sum_congr rfl fun i _ ↦ s.site x i)

theorem over_half (x : Fin n → ℝ) (i : I) :
    Over D' I' x (halfSite (s.e i).val) ↔ Over D I (s.point x) (halfSite i.val) := by
  have he (j : I) : halfSite (s.e i).val (s.e j).val = halfSite i.val j.val := by
    by_cases hn : j = i
    · subst j;rw [half_here,half_here]
    rw [half_away (show (s.e j).val ≠ (s.e i).val from
      fun e ↦ hn (s.e.injective (Subtype.ext e))),half_away (show j.val ≠ i.val from
      fun e ↦ hn (Subtype.ext e))]
  constructor
  · intro hu j hj
    let k : I := ⟨j,hj⟩
    exact (s.site x k).symm.trans ((hu _ (s.e k).property).trans (he k))
  intro hu j hj
  obtain ⟨k,hk⟩ := s.e.surjective ⟨j,hj⟩
  have hh := (s.site x k).trans ((hu _ k.property).trans (he k).symm)
  rw [hk] at hh
  exact hh

theorem data (h : LocalData D F γ I) (hm : MassRows D' F' γ') : LocalData D' F' γ' I' := by
  refine ⟨hm,fun j hj ↦ ?_,fun r ↦ ?_⟩
  · obtain ⟨i,hi⟩ := s.e.surjective ⟨j,hj⟩
    obtain ⟨x,hx,he⟩ := half_feasible h i.property
    obtain ⟨y,rfl⟩ := s.onto x
    have ht := (s.over_half y i).mpr he
    rw [hi] at ht
    exact lift_from_half hm hj ⟨y,(s.box _).mpr hx,ht⟩
  rw [← display_eval (show total D' I' = ∑ i ∈ I', D'.row i from rfl)]
  refine target_unique hm (fun z hz ↦ ?_) r
  obtain ⟨w,hw,hw'⟩ := (s.transfer h.rows hm _).mp ⟨z,rfl,hz⟩
  obtain ⟨k,hk⟩ := wt_target h hw'
  rw [hw,← s.weight,← total_eval,realVec_dot] at hk
  have he : total D' I' ⬝ᵥ z = 2 + 3*k := by exact_mod_cast hk
  unfold TargetResidue
  omega

theorem global (G : Global h μ) (h' : LocalData D' F' γ' I') (he : s.point x = μ) :
    Global h' x := by
  have hc := G.common.change s.toChange he
  refine ⟨s.exclusion h.rows h'.rows G.excludes,hc.interior,
    by simpa only [Grid,Int.cast_ofNat] using hc.grid,fun y t ht ↦ ?_⟩
  obtain ⟨q,hq,hq'⟩ := s.candidate h.rows h'.rows G.excludes ht
  rw [s.weight,← hq',he]
  exact G.minimum _ _ hq

end SitesMap

theorem shift_data (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hv : Vertex D F v) (hw : wt D I v = 0) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
      (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ)
      (γ' : Fin n → ℤ) (I' : Finset ι') (s : SitesMap D F D' F' v I I')
      (h' : LocalData D' F' γ' I'), Excludes D' F' γ' ∧
      ∀ μ, Global h μ → ∃ x, s.point x = μ ∧ Global h' x ∧ wt D' I' x = wt D I μ := by
  obtain ⟨ι',κ',fi,fk,D',F',γ',hm,⟨c⟩⟩ := change_exists h.rows hex hv
    (zero_chart h hex hv (Or.inl hw))
  obtain ⟨I',s,_⟩ := c.sites h hv.1 hw
  have h' := s.data h hm
  refine ⟨ι',κ',fi,fk,D',F',γ',I',s,h',s.exclusion h.rows hm hex,fun μ G ↦ ?_⟩
  obtain ⟨x,hx⟩ := s.onto μ
  exact ⟨x,hx,s.global G h' hx,by rw [s.weight,hx]⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
