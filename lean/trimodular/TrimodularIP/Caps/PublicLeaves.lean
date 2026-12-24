import TrimodularChallenges.CapsLeaves
import TrimodularIP.Caps.PublicSpokes
import TrimodularIP.Caps.FourLeaves
import TrimodularIP.Caps.Ordinary
import TrimodularIP.Caps.Three

/-! # Claims on leaves and covering rows, with no lift hypothesis on the display -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Representatives Sites Sites.Projection Finset
open scoped Classical

theorem fourPrivateLeaves : FourPrivateLeaves := by
  intro A h hx hl
  have ht := h.noTwo_iff.mpr (no_two h.localData hx)
  have hc : Caps.Complete h.localData := fun i hi j hj hn ↦
    (h.linked_iff ht hi hj hn).mp (hl i hi j hj hn)
  constructor
  · intro S p hp hS hpS hs hw
    have L : Caps.Leaves A.D A.F A.I S p := by
      refine ⟨hp,hS,hpS,fun i hi ↦ ?_⟩
      obtain ⟨a,ha⟩ := hw i hi
      exact ⟨a,(h.spoke_iff S p i a).mp ha⟩
    rcases Caps.fourLeaves h.localData hx hc S p L hs with c|f
    · have C := (h.cap_iff _).mpr c
      exact .inl ⟨fun i hi j hj hij ↦ C.triple p (by simp) i (mem_insert_of_mem hi)
        j (mem_insert_of_mem hj) (fun e ↦ hpS (e.symm ▸ hi)) (fun e ↦ hpS (e.symm ▸ hj)) hij,C⟩
    right
    simpa only [Caps.FullStar,h.hit_iff] using f
  intro S ho hs i hi j hj hij a hf ha hb k hk x hu
  have o := (h.ordinary_iff S).mp ho
  have w : Caps.PairRow A.D A.F A.I i j a :=
    ⟨hf,(h.through_iff _ _).mp ha,(h.through_iff _ _).mp hb⟩
  rw [h.lifts_eq (o.1.inside hk)] at hu
  split
  · next he =>
      rcases he with rfl|rfl
      · exact Caps.universalLift w.left hu
      exact Caps.universalLift w.right hu
  next he =>
    push Not at he
    exact Caps.Ordinary.miss o hx hc hs hi hj hk hij he.1.symm he.2.symm w hu

/-- The lift part of H1 follows for *any* displayed minimizer.
Without a lift at i the row H − 3Dᵢ stays nonnegative on all rays. -/
theorem SiteSystem.localOfDisplay {A : SiteSystem} {H Y : Fin A.n → ℤ}
    (h : MassRows A.D A.F A.γ)
    (hex : ∀ r, PrimitiveExtremeRay A.D r → ¬ TargetResidue A.γ r)
    (hI : H = ∑ i ∈ A.I, A.D.row i) (hH : HeightCandidate A.D A.γ H)
    (hm : ∀ c, HeightCandidate A.D A.γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (A.D *ᵥ Y) i) : A.Local := by
  refine ⟨h,?_,fun r ↦ (display_eval hI r) ▸ hH.2 r⟩
  intro i hi
  by_contra hn
  let f := H - (3:ℤ) • A.D.row i
  have fe (z) : f ⬝ᵥ z = H ⬝ᵥ z - 3 * (A.D *ᵥ z) i := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]; rfl
  have fr (r) (hr : PositionRay A.D r) : 0 ≤ f ⬝ᵥ r := by
    have hpr := (positionRay_iff h.rounding).mp hr
    have hs := display_eval hI r
    have hh : 0 ≤ ∑ j ∈ A.I, (A.D *ᵥ r) j := sum_nonneg fun j _ ↦ hr.2 j
    rw [fe]
    rcases hr.binary h.tu i with he|he
    · omega
    have he' := hex r hpr
    unfold TargetResidue at he'
    have := hH.2 r
    have hi' : 1 ≤ H ⬝ᵥ r := by
      have hsum := sum_erase_add A.I (A.D *ᵥ r) hi
      have : 0 ≤ ∑ j ∈ A.I.erase i, (A.D *ᵥ r) j := sum_nonneg fun j _ ↦ hr.2 j
      omega
    by_contra! hlt
    apply hn
    refine ⟨r,hpr,he,fun j hj hj' ↦ ?_⟩
    have hz : ∑ j ∈ A.I.erase i, (A.D *ᵥ r) j = 0 := by
      have := sum_erase_add A.I (A.D *ᵥ r) hi
      omega
    exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hr.2 j)).mp hz j (mem_erase.mpr ⟨hj',hj⟩)
  have ha : HeightCandidate A.D A.γ f := by
    refine ⟨fun y hy' ↦ ?_,fun z ↦ by rw [fe]; have := hH.2 z; omega⟩
    obtain ⟨k,r,w,_,hr,rfl⟩ := decomposePositionReal h.rounding hy'
    rw [dotProduct_sum]
    refine sum_nonneg fun j _ ↦ ?_
    rw [dotProduct_smul,smul_eq_mul,realVec_dot]
    exact mul_nonneg (hr j).2.le (Int.cast_nonneg (fr _ (hr j).1))
  have := hm f ha
  rw [fe] at this
  have := hy i
  omega

theorem threeFreeRows : ThreeFreeRows := by
  intro B
  refine ⟨Caps.overlapBound B,?_⟩
  intro A H Y hr hex hI hH hm hy hB
  have h := SiteSystem.localOfDisplay (A := A) hr hex hI hH hm (fun i ↦ (hy i).1)
  have hc (R) (hw : A.CoveringThree R) : Caps.ThreeCover A.D A.F A.I R :=
    ⟨hw.1,by simpa only [h.through_iff] using hw.2⟩
  obtain ⟨ho,hs⟩ := Caps.three h.localData
    (fun r hpr ↦ hex r ((positionRay_iff hr.rounding).mp hpr)) hI hm (fun i ↦ (hy i).1) hB
  constructor
  · intro R hw
    simpa only [Caps.doubleSites,h.through_iff] using ho R (hc R hw)
  intro hd
  obtain ⟨hn,hp⟩ := hs hd
  constructor
  · intro a b ha hb hab
    apply hn a b ha hb
    simpa only [h.through_iff] using hab
  intro R hw t
  simpa only [Caps.PrivateSite,h.through_iff] using hp R (hc R hw) t

end GroupOptimization.TrimodularIP
