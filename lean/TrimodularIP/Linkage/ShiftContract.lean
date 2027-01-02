import TrimodularChallenges.Shift
import TrimodularIP.Sites.ProjectionContract
import TrimodularIP.Obstruction.LinkageContract
import TrimodularIP.Sites.Shift
import TrimodularIP.Sites.FiberImage

/-! # Claim 6.D in physical slack and site coordinates -/

noncomputable section
namespace GroupOptimization.TrimodularIP
open Finset Matrix Circuits Sites Sites.Projection
open scoped Classical

namespace SiteSystem

variable {A : SiteSystem}

theorem ofLocalData (h : LocalData A.D A.F A.γ A.I) : A.Local := by
  refine ⟨h.rows,?_,h.character⟩
  intro i hi
  obtain ⟨r,hr,he,hz⟩ := h.lifts i hi
  exact ⟨r,(positionRay_iff h.rows.rounding).mp hr,he,hz⟩

theorem Local.ofGlobal (h : A.Local) (g : Global h.localData A.μ) : A.GloballyMinimizing := by
  refine ⟨h.rows,h.lifts,h.character,g.excludes,?_,?_,?_⟩
  · intro a
    rw [physicalSlack_eq]
    exact g.interior a
  · intro a
    rw [physicalSlack_eq]
    exact g.grid a
  intro v hv q hn ht hr
  have grid : Grid A.D A.F 3 v := by
    simpa only [Grid,physicalSlack_eq,Int.cast_ofNat] using hv.2.2
  rw [weight_eq,slackSum_eq]
  rw [slackSum_eq] at ht
  refine g.minimum v q ⟨⟨hv.1,hv.2.1⟩,grid_three h.rows g.excludes ⟨hv.1,hv.2.1⟩ grid,hn,ht,?_⟩
  simpa only [slackSum_eq] using hr

variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev rebase (A : SiteSystem) (D : Matrix ι (Fin A.n) ℤ) (F : Matrix κ (Fin A.n) ℝ)
    (γ : Fin A.n → ℤ) (I : Finset ι) (x : Fin A.n → ℝ) : SiteSystem :=
  { ι := ι, κ := κ, n := A.n, D := D, F := F, γ := γ, I := I, μ := x }

variable {D : Matrix ι (Fin A.n) ℤ} {F : Matrix κ (Fin A.n) ℝ} {γ : Fin A.n → ℤ}
  {I : Finset ι} {v : Fin A.n → ℝ}

theorem Local.originMap (h : A.Local) (s : SitesMap A.D A.F D F v A.I I)
    (h' : LocalData D F γ I) :
    ∃ x, (A.rebase D F γ I x).Local ∧
      ∃ m : A.OriginMap (A.rebase D F γ I x) v, m.L = s.L ∧ m.e = s.e := by
  obtain ⟨x,hx'⟩ := s.onto A.μ
  let B := A.rebase D F γ I x
  have hb : B.Local := ofLocalData h'
  refine ⟨x,hb,⟨s.L,s.e,hx',?_,?_,s.transfer h.rows h'.rows,s.site,
    fun _ _ he ↦ s.projection he,?_,?_,?_⟩,rfl,rfl⟩
  · intro b
    obtain ⟨a,ha⟩ := s.forward b
    refine ⟨a,fun y ↦ ?_⟩
    rw [physicalSlack_eq,physicalSlack_eq]
    exact ha y
  · intro a
    obtain ⟨b,hb⟩ := s.backward a
    refine ⟨b,fun y ↦ ?_⟩
    rw [physicalSlack_eq,physicalSlack_eq]
    exact hb y
  · intro S hs T ht he
    rw [h.hit_iff,hb.hit_iff]
    exact SitesMap.Correspond.hit (s := s) ⟨hs,ht,he⟩ h.localData h'
  · intro b hp g
    simp only [bound_eq,h.coeff_eq]
    constructor
    · rintro ⟨q,hq,hq',he⟩
      obtain ⟨t,ht,ht',_,hc⟩ := s.preserve h.localData h' hq (hq'.symm ▸ hp)
      exact ⟨t,ht,ht'.trans hq',fun i ↦
        (congrFun (hb.coeff_eq t) (s.e i)).trans ((hc i).trans (he i))⟩
    rintro ⟨t,ht,ht',he⟩
    obtain ⟨q,hq,hq',_,hc⟩ := s.inverse.preserve h' h.localData ht (ht'.symm ▸ hp)
    refine ⟨q,hq,hq'.trans ht',fun i ↦ ?_⟩
    have he' := (hc (s.e i)).trans ((congrFun (hb.coeff_eq t) (s.e i)).symm.trans (he i))
    change coeff h.localData q (s.e.symm (s.e i)) = g i at he'
    rwa [Equiv.symm_apply_apply] at he'
  intro g
  refine ⟨hb.ofGlobal (s.global g.globalData h' hx'),?_⟩
  rw [weight_eq,weight_eq]
  exact (s.weight x).trans (congrArg (wt A.D A.I) hx')

end SiteSystem

theorem recessionShift : RecessionShift := by
  intro A h hx d hd he j hj v
  have hz : realVec d ∈ kernel A.D A.I := mem_kernel.mpr fun i hi ↦ by
    simpa using he.2 i hi
  obtain ⟨hv,hw,ι,κ,fi,fk,D,F,γ,I,s,h',hx',_⟩ :=
    shift (j := j) h.localData hx ((positionRay_iff h.rows.rounding).mpr hd) hz hj
  obtain ⟨x,hb,m,hL,heq⟩ := h.originMap s h'
  rw [wt_eval] at hw
  refine ⟨hv.1,hv.2,hw,A.rebase D F γ I x,hb,hx',m,?_,?_⟩
  · unfold SiteSystem.OriginMap.RowChanges
    rw [hL]
    exact ⟨s.shift_position,s.shift_centered⟩
  unfold SiteSystem.OriginMap.SameImages
  rw [hL,heq]
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,t,ht,ht'⟩ := s.realize hz
    refine ⟨y,hy,t*(1/3),by positivity,?_⟩
    simpa only [thirdStep,smul_smul] using ht'
  · intro y hy
    obtain ⟨z,hz,t,ht,ht'⟩ := s.reverse_realize hy
    refine ⟨z,hz,t*(1/3),by positivity,?_⟩
    simpa only [thirdStep,smul_smul] using ht'
  · intro W _ _ f hf u u' hu
    exact s.fiber_image f (by simp [thirdStep,hf]) u u' hu
  intro g hg i a
  have hv' : g (thirdStep d) = 0 := by simp [thirdStep,hg]
  refine and_congr (s.lower (P' := g.comp s.L.toLinearMap) hv' (fun _ ↦ rfl) i a) ?_
  have him : g '' fiber A.D A.I {i.val} =
      (fun y ↦ g (s.L y)) '' fiber D I {(s.e i).val} := by
    apply s.fiber_image g hv' (bit {i.val}) (bit {(s.e i).val})
    intro k
    simp only [bit,(SitesMap.Correspond.single s i).2.2 k]
  exact Set.ext_iff.mp him a

end GroupOptimization.TrimodularIP
