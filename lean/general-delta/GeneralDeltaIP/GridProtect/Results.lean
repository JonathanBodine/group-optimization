import GeneralDeltaChallenges.GridFilter
import GeneralDeltaIP.GridWhole.Results
import GeneralDeltaIP.GridSeries.Results
import GeneralDeltaIP.GridStraddle.Results
import GeneralDeltaIP.GridShrink.Basic

/-! # Preserving one terminal pair while retaining nullity -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Protect

variable {E : Type} [Fintype E]

/-- Pinning labels increases nullity by at most the number of pins. -/
theorem pin_nullity (U : Space E) (A Z : Set E) :
    nullity U Z ≤ nullity (center U A) Z ∧
    nullity (center U A) Z ≤ nullity U Z + A.ncard := by
  have lo := Linking.mono U (show Z ⊆ Z ∪ A from Set.subset_union_left)
  have pin := Outside.pin_rank U A Z
  have hi := Capacity.subadd U Z A
  have size := Capacity.card U A
  unfold nullity
  omega

/-- Apply bundle extraction in a restriction. The padded positions are
free, so none can belong to one of the resulting strands. -/
theorem extract_inside {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    ∃ a : ℕ, ∀ {E : Type} [Fintype E] (V : Space E) (Z : Set E),
      OmitBoth n V → a ≤ nullity V Z →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle V P ∧ ⋃₀ P ⊆ Z := by
  obtain ⟨a,_,extract⟩ := bundleExtraction n d hn (by omega)
  refine ⟨a,?_⟩
  intro E _ V Z excluded big
  have same : nullity (free V Zᶜ) Z = nullity V Z := by
    rw [nullity,freeRank,Set.sdiff_eq,compl_compl,Set.inter_self,
      Set.inter_compl_self,Set.ncard_empty,add_zero]
    rfl
  have high := (big.trans_eq same.symm).trans
    (nullity_mono (free V Zᶜ) (Set.subset_univ Z))
  obtain ⟨P,size,p⟩ := extract _ (paddedExclusion n V Zᶜ excluded).2 high
  have many := hd.trans_eq size.symm
  exact ⟨P,size,Series.lift p many,fun i hi ↦ not_not.mp
    (Set.disjoint_left.mp (Series.avoid p many) hi)⟩

end Protect

theorem preserveOne_of_shrink (shrinkBase : TestShrink) : PreserveOne := by
  intro n b hn hb
  obtain ⟨t,high,strands⟩ := wholeStrands n b hn hb
  refine ⟨t+2,by omega,?_⟩
  intro u hu
  obtain ⟨r,large,take⟩ := strands (u+1) (by omega)
  obtain ⟨a,extract⟩ := Protect.extract_inside hn (show 3 ≤ r by omega)
  refine ⟨max u (a + 2*t),le_max_left _ _,?_⟩
  intro E _ U C D Z excluded sep off small con many
  obtain ⟨X,xc,Y,yd,I,_,sx,sy,link,same⟩ := shrinkBase U C D t sep small con
  let V := center U I
  have big : a ≤ nullity V Z := by
    rw [← same] at many
    have count := Set.ncard_union_le X Y
    have loss := (Protect.pin_nullity (center U I) (X ∪ Y) Z).2
    unfold V
    omega
  have exc : OmitBoth n V := (paddedExclusion n U I excluded).1
  obtain ⟨P,size,p,sub⟩ := extract V Z exc big
  have dis := off.mono (Set.union_subset_union xc yd) sub
  obtain ⟨Q,qp,num,keep⟩ := take V X Y P exc (sep.mono xc yd) link p dis size.ge
  refine ⟨⋃₀ Q,(Set.sUnion_mono qp).trans sub,?_,?_⟩
  · have enough := (p.subset qp).size
    rw [num] at enough
    rw [← same]
    have lower := (Protect.pin_nullity V (X ∪ Y) (⋃₀ Q)).1
    exact (Nat.le_of_succ_le_succ enough).trans lower
  unfold V at keep
  rw [← center_union,Set.union_comm,center_union] at keep
  exact keep.unpin.mono xc yd

end GroupOptimization.GeneralDeltaIP.Grid
