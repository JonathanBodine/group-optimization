import TrimodularChallenges.Propagation
import TrimodularIP.Linkage.BorderContract
import TrimodularIP.Obstruction.Five
import TrimodularIP.Issues.FreeValue

/-! # Claims 6.A and 6.B including the correction to the recession value -/

namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

namespace SiteSystem.Local
variable {A : SiteSystem} (h : A.Local)
include h

theorem universal_iff {i : A.ι} (hi : i ∈ A.I) (P : A.Cost) :
    A.Universal P i ↔ Projection.Universal A.D A.I P i := by
  simp only [SiteSystem.Universal,Projection.Universal,h.lift_iff hi]

theorem unitMin_iff {i : A.ι} (hi : i ∈ A.I) {P : A.Cost} (hf : A.Free P) (a : ℝ) :
    A.UnitMin P i a ↔ Projection.UnitMin A.D A.I P i a := by
  constructor
  · rintro ⟨hl,x,hx,he⟩
    obtain ⟨b,hb,r,hr,er⟩ := Projection.minimum h.localData hi (P := P) hf
    have hab := hl _ (lift_mem h.localData hr)
    exact ⟨hl,r,hr,le_antisymm (er.le.trans ((hb _ hx).trans he.le)) hab⟩
  rintro ⟨hl,r,hr,he⟩
  exact ⟨hl,_,lift_mem h.localData hr,he⟩

theorem single_iff {i j : A.ι} (hi : i ∈ A.I) (hj : j ∈ A.I) :
    A.Single i j ↔ Projection.Single A.D A.F A.I {i,j} := by
  simp only [SiteSystem.Single,Projection.Single,h.universal_iff hi,h.universal_iff hj,
    forall_mem_insert,mem_singleton,forall_eq]
  rfl

theorem certificate_iff {i j : A.ι} (hi : i ∈ A.I) (hj : j ∈ A.I) :
    A.Certificate i j ↔ Projection.Certificate A.D A.F A.I {i,j} := by
  simp only [SiteSystem.Certificate,Projection.Certificate,h.single_iff hi hj,
    forall_mem_insert,mem_singleton,forall_eq]
  rfl

end SiteSystem.Local

open Issues.FreeValue in
theorem freeRowMinimum : FreeRowMinimum := by
  constructor
  · intro A h hx k hf
    constructor
    · intro y hy
      apply add_nonneg (hf y hy)
      apply div_nonneg _ (by norm_num)
      exact sum_nonneg fun i _ ↦ hy.1 i
    intro x hn onFiber eligible score
    have he (W) : eligible W ↔ Admissible A.D A.I (centered A.F k) W := by
      apply and_congr_right
      intro hs
      simp only [h.marked_iff]
      exact and_congr (forall_congr' fun i ↦ forall_congr' fun hi ↦
        h.universal_iff (hs hi) _) Iff.rfl
    obtain ⟨y,W,hy,ho,hw,eq,hmin,hmax⟩ := freeValue (k := k) h.localData hx hf hn
    exact ⟨y,W,⟨hy,ho⟩,(he W).mpr hw,eq,fun z hz ↦ hmin z hz.1 hz.2,
      fun T ht ↦ hmax T ((he T).mp ht)⟩
  obtain ⟨h,hx,hf,hy,he⟩ := counterexample
  let A : SiteSystem := { ι := Fin 2, κ := Unit, n := 2, D := D, F := F, γ := γ, I := I, μ := 0 }
  have hl : A.Local := by
    refine ⟨h.rows,fun i hi ↦ ?_,h.character⟩
    obtain ⟨r,hr,h1,h0⟩ := h.lifts i hi
    exact ⟨r,(positionRay_iff h.rows.rounding).mp hr,h1,h0⟩
  rw [wt_eval] at he
  exact ⟨A,hl,hx,(),hf,![0,1],hy,he⟩

theorem fiveUniversalHits : FiveUniversalHits := by
  intro A h hx S hs k hu
  simp only [h.marked_iff]
  exact Obstruction.five (k := k) h.localData hx hs fun i hi ↦
    (h.universal_iff (hs hi) _).mp (hu i hi)

end GroupOptimization.TrimodularIP
