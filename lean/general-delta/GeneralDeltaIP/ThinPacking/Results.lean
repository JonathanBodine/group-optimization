import GeneralDeltaIP.ThinPacking.Obstruction
import GeneralDeltaIP.LiftRestriction.Results
import GeneralDeltaIP.ThinPacking.Lattice
import GeneralDeltaIP.FullWidth.Results
import GeneralDeltaIP.UnionPacking.Results
import GeneralDeltaIP.PackingDual.Results

/-! # Loss of rank on bounded unions from positive circuit packing -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

theorem packingReduction : PackingReduction := by
  intro N h b T F tu full pack
  exact cover_of_packed (packed_words tu full pack)

theorem thinViaPacking : ThinViaPacking := by
  intro packing a d _ _ c
  obtain ⟨b,_,pack⟩ := packing c
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  have pos : 0 < τ := by
    have := Nat.factorial_pos d
    unfold τ
    positivity
  obtain ⟨K,hK,tiny⟩ := wide_lift (a+1) (Nat.succ_pos _) τ pos
  obtain ⟨k,large⟩ := fullWidth d K hK
  refine ⟨k,?_⟩
  intro N h r T W hr s z hz _ m f hf A hc
  let F := unionSupport f A
  by_contra bad
  push Not at bad
  have eq : r = a+1 := by
    have hi := (bad ∅ (by simp)).trans_le (gainRank_le T W _)
    omega
  subst r
  have robust (S : Finset (Fin N)) (hS : S.card ≤ k) : gainRank T W (F \ S) = a + 1 :=
    le_antisymm (gainRank_le ..) (bad S hS)
  have width := large T W s F robust (union_face hf.toPartition hz A d)
  obtain ⟨x,v,hx,box,ht,hw,ne⟩ := tiny T W F width
  have lim := unionPacking T z hz f hf A
  have limit : PackLimit T F c := fun n g hg h ↦ (lim n g hg h).trans hc
  have cover := packingReduction T F s.tu s.full (pack T F s.tu s.full limit)
  exact ne (noSmallGain T W s F cover x v hx box ht hw)

end GroupOptimization.GeneralDeltaIP.Gain
