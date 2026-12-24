import TrimodularChallenges.Sites
import TrimodularIP.Sites.Restriction
import TrimodularIP.Sites.Transport

/-! # Support-face and minimizing-site contracts in original coordinates -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Function Filter Sites
open scoped Classical

theorem restrictionToSupportFace : RestrictionToSupportFace := by
  intro ι κ _ _ n D F γ v h hv hb hex S
  obtain ⟨s,P,u,Y,c,hY,hy,hb',hd,hf,he,hr,hm⟩ := support_restriction h hv hb hex
  have h' := Face.rounding c h hb'
  refine ⟨s,P,Y,hY,c.lattice,?_,c.slab F,c.extreme,h',Face.minor hb' S,hd,hf,he,
    fun r hq ↦ hr r ((positionRay_iff h').mpr hq),hm,?_⟩
  · refine ⟨?_,c.injective.injOn,?_⟩
    · intro x hx
      refine ⟨(c.cone x).mp hx,fun i hi ↦ ?_⟩
      rw [← realVec_mulVec] at hi
      have hz : (D *ᵥ v) i = 0 := by simpa using hi
      exact not_ne_iff.mp (fun hn ↦ c.supported x hn hz)
    intro y hy
    have hs : support (realMat D *ᵥ y) ⊆ S := by
      intro i hi hz
      apply hi
      apply hy.2 i
      rw [← realVec_mulVec,realVec_apply,hz,Int.cast_zero]
    refine ⟨_,(c.cone _).mpr ?_,c.inverse y hs⟩
    rw [c.inverse y hs]
    exact hy.1
  intro l hl hlv
  obtain ⟨hl',hs,hcount,hmap⟩ := c.decomposition h hb' l
    (fun r hq ↦ (positionRay_iff h.rounding).mpr (hl r hq)) (by rw [hlv])
  refine ⟨_,fun r hq ↦ (positionRay_iff h').mp (hl' r hq),?_,hcount,hmap⟩
  exact hs.trans (by rw [hlv,hy])

theorem minimizingSumOfPositions : MinimizingSumOfPositions := by
  constructor
  · intro ι κ _ _ n D F γ Y B h _ hy hex minimal
    have hY (i) : 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ ⌈B⌉ :=
      ⟨(hy i).1,by exact_mod_cast (hy i).2.trans (Int.le_ceil B)⟩
    obtain ⟨hm,hd⟩ := minimizing_display h.rounding h.tu hY
      (fun r hr ↦ hex r ((positionRay_iff h.rounding).mp hr))
    refine ⟨hm,fun H hH ↦ ?_⟩
    obtain ⟨I,he,hl,hi,hr,_⟩ := hd H hH.1 hH.2
    refine ⟨I,he,?_,hi,fun r hq ↦ hr r ((positionRay_iff h.rounding).mpr hq)⟩
    intro i hi
    obtain ⟨r,hq,h1,h0⟩ := hl i hi
    exact ⟨r,(positionRay_iff h.rounding).mp hq,h1,h0⟩
  intro B ι κ _ _ n D F γ Y H I l hm hb hh he hr hs hw
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hw.eventually (eventually_gt_atTop (⌈B⌉₊ * k))] with t ht
  have hc := charged_multiset (H := H t) (D := D t) (γ := γ t) (s := l t) (hh t)
    (fun r hq ↦ (positionRay_iff (hm t).rounding).mpr (hr t r hq))
  rw [hs t,he t,dotProduct_comm,dotProduct_sum] at hc
  have hu : ((l t).filter (Charged (γ t))).card ≤ ⌈B⌉₊ * (I t).card := by
    have hsum : ∑ i ∈ I t, Y t ⬝ᵥ (D t).row i ≤ ∑ _i ∈ I t, (⌈B⌉₊ : ℤ) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [dotProduct_comm]
      change (D t *ᵥ Y t) i ≤ _
      exact_mod_cast (hb t i).trans (Nat.le_ceil B)
    rw [sum_const,nsmul_eq_mul,mul_comm] at hsum
    exact_mod_cast hc.trans hsum
  exact le_of_not_ge (fun h ↦ ht.not_ge (hu.trans (Nat.mul_le_mul_left _ h)))

end GroupOptimization.TrimodularIP
