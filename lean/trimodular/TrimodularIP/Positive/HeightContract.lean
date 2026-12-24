import TrimodularChallenges.HeightOne
import TrimodularIP.Structural

/-! # Lemma 10.3 from the uniform estimate for leaf packings -/

namespace GroupOptimization.TrimodularIP

open Filter

theorem excludeHeightOne : ExcludeHeightOne := by
  intro A h hd
  obtain ⟨C,hC⟩ := positiveHeightOne
  obtain ⟨k,hk⟩ := (hd.eventually (eventually_gt_atTop C)).exists
  obtain ⟨L,z,j,B,hm,hp,hv,he,hf,hg,hl,hB,_,hj,hs,ht,hr⟩ := h k
  have H : Positive.HeightData (A k).D (A k).F j (A k).v (A k).S B (A k).J L :=
    ⟨⟨hf,hj,hs⟩,⟨hv,he⟩,hg,hl,by omega,ht⟩
  apply hk.not_ge
  apply hC hm H hp
  intro i hi
  obtain ⟨ho,hb,hu⟩ := hr i hi
  exact ⟨fun a ha ↦ ⟨ho ha,fun ha' ↦ ha (hb a ha')⟩,hu⟩

end GroupOptimization.TrimodularIP
