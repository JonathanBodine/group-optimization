import GeneralDeltaIP.WordSplit.Rounding
import GeneralDeltaIP.CutEquivalence.Results
import GeneralDeltaIP.SignedCopies.Results

/-! # Alternative certificates for the TU splitting hypothesis

A proper cut only needs to be found on a binary word. The quantitative
bound is preserved when passing from words to arbitrary signed vectors.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem wordReduction : WordReduction := by
  intro a d
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro N m r T W hr st u p q n hu ht hp hw hn
    have step := (cutEquivalence T W hB).mpr (h T W hr st.tu st.full st.pivot st.bound)
    obtain ⟨v,j,hj,hjn,hT,hW,hv⟩ := step u p q n ht hp hw hn
    refine ⟨v,j,hj,hjn,hT,hW,fun i ↦ ?_⟩
    have := hu i
    have := hv i
    omega
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro N m r T W hr tu full pivot bound
    exact (cutEquivalence T W hB).mp (signedCopies h T W hr ⟨tu,full,pivot,bound⟩)

theorem roundingReduction : RoundingReduction := fun a d h ↦ (wordReduction a d).mpr h.cuts

end GroupOptimization.GeneralDeltaIP.Gain
