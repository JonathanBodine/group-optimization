import GeneralDeltaChallenges.AstraPlanarNetworks
import Mathlib.Topology.Piecewise

/-! # Simple arcs, reversal and concatenation -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}

theorem Track.ne (h : Track a b U) : a ≠ b := by
  obtain ⟨f,_,hf,rfl,rfl,rfl⟩ := h
  exact fun e ↦ zero_ne_one (hf (by simp) (by simp) e)

theorem Track.symm (h : Track a b U) : Track b a U := by
  obtain ⟨f,hf,gf,rfl,rfl,rfl⟩ := h
  have swap : MapsTo (fun t : ℝ ↦ 1-t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨_,hf.comp (by fun_prop) swap,fun s hs t ht h ↦ ?_,by simp,by simp,?_⟩
  · have eq : 1-s = 1-t := gf (swap hs) (swap ht) h
    linarith
  ext z
  simp only [mem_image,mem_Ioo,Function.comp_apply]
  constructor <;> rintro ⟨t,h,rfl⟩ <;>
    exact ⟨1-t,⟨by linarith [h.2],by linarith [h.1]⟩,by simp⟩

theorem Track.avoids (h : Track a b U) : a ∉ U := by
  obtain ⟨f,_,hf,rfl,_,rfl⟩ := h
  rintro ⟨t,ht,he⟩
  exact ht.1.ne' (hf (Ioo_subset_Icc_self ht) (by simp) he)

theorem Track.apply {F : Point → Point} (h : Track a b U) (c : Continuous F)
    (i : Function.Injective F) : Track (F a) (F b) (F '' U) := by
  obtain ⟨f,hf,gf,rfl,rfl,rfl⟩ := h
  exact ⟨F ∘ f,c.comp_continuousOn hf,fun _ x _ y e ↦ gf x y (i e),rfl,rfl,by rw [image_image]; rfl⟩

theorem Track.glue (h : Track a b U) (g : Track b c T)
    (ne : a ≠ c) (off : a ∉ T) (out : c ∉ U) (d : Disjoint U T) :
    Track a c (U ∪ {b} ∪ T) := by
  obtain ⟨f,hf,gf,rfl,rfl,rfl⟩ := h
  obtain ⟨l,hl,gl,e,rfl,rfl⟩ := g
  let k := fun t : ℝ ↦ if t ≤ 1/2 then f (2*t) else l (2*t-1)
  have left {t} (h : t ≤ 1/2) : k t = f (2*t) := ite_eq_left h
  have right {t} (h : 1/2 ≤ t) : k t = l (2*t-1) := by
    unfold k
    split_ifs with a
    · rw [show 2*t = 1 by linarith,sub_self,e]
    rfl
  have A : MapsTo (fun t : ℝ ↦ 2*t) (Icc 0 (1/2)) (Icc 0 1) :=
    fun _ h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩
  have B : MapsTo (fun t : ℝ ↦ 2*t-1) (Icc (1/2) 1) (Icc 0 1) :=
    fun _ h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩
  have cross {s t : ℝ} (as : 0 ≤ s) (bs : s < 1/2) (at' : 1/2 < t) (bt : t ≤ 1)
      (eq : k s = k t) : False := by
    rw [left bs.le,right at'.le] at eq
    rcases as.eq_or_lt with rfl|ps <;> rcases bt.eq_or_lt with rfl|pt
    · exact ne (by norm_num at eq; exact eq)
    · exact off ⟨2*t-1,⟨by linarith,by linarith⟩,by simpa using eq.symm⟩
    · exact out ⟨2*s,⟨by linarith,by linarith⟩,by norm_num at eq; exact eq⟩
    exact Set.disjoint_left.mp d ⟨2*s,⟨by linarith,by linarith⟩,eq⟩
      ⟨2*t-1,⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨k,?_,?_,by simp [k],by norm_num [k],?_⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1)]
    exact ((hf.comp (by fun_prop) A).congr (fun _ h ↦ left h.2)).union_of_isClosed
      ((hl.comp (by fun_prop) B).congr (fun _ h ↦ right h.1)) isClosed_Icc isClosed_Icc
  · intro s hs t ht eq
    by_cases both : s ≤ 1/2 ∧ t ≤ 1/2
    · rw [left both.1,left both.2] at eq
      have := gf (A ⟨hs.1,both.1⟩) (A ⟨ht.1,both.2⟩) eq
      linarith
    by_cases last : 1/2 ≤ s ∧ 1/2 ≤ t
    · rw [right last.1,right last.2] at eq
      have := gl (B ⟨last.1,hs.2⟩) (B ⟨last.2,ht.2⟩) eq
      linarith
    rcases lt_or_ge s (1/2) with l|l
    · exact (cross hs.1 l (lt_of_not_ge fun g ↦ both ⟨l.le,g⟩) ht.2 eq).elim
    have r := lt_of_not_ge fun g ↦ last ⟨l,g⟩
    exact (cross ht.1 r (lt_of_not_ge fun g ↦ both ⟨g,r.le⟩) hs.2 eq.symm).elim
  · ext z
    simp only [mem_union,mem_singleton_iff,mem_image,mem_Ioo]
    constructor
    · rintro ((⟨s,⟨hs,gs⟩,rfl⟩|rfl)|⟨s,⟨hs,gs⟩,rfl⟩)
      · exact ⟨s/2,⟨by linarith,by linarith⟩,by rw [left (by linarith),show 2*(s/2) = s by ring]⟩
      · exact ⟨1/2,by norm_num,by rw [left le_rfl]; norm_num⟩
      · exact ⟨(s+1)/2,⟨by linarith,by linarith⟩,by rw [right (by linarith),
          show 2*((s+1)/2)-1 = s by ring]⟩
    · rintro ⟨s,⟨hs,gs⟩,rfl⟩
      rcases lt_trichotomy s (1/2) with l|rfl|l
      · exact .inl (.inl ⟨2*s,⟨by linarith,by linarith⟩,(left l.le).symm⟩)
      · exact .inl (.inr (by rw [left le_rfl]; norm_num))
      · exact .inr ⟨2*s-1,⟨by linarith,by linarith⟩,(right l.le).symm⟩

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
