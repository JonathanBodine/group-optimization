import TrimodularChallenges.Batches
import TrimodularIP.Structure.Extreme
import TrimodularIP.Rounding.Dyadic

/-! # Lemma 8.9 in the original cone coordinates -/

namespace GroupOptimization.TrimodularIP

/-- The more general rounding lemma does not need the unused upper
bound on ε or the extra sign on the rest of the position face. -/
theorem batchedRounding : BatchedRounding := by
  intro R c ε hc hε _
  obtain ⟨B,h⟩ := dyadicBatchedRounding R hc hε
  refine ⟨B,?_⟩
  intro ι κ _ _ n D F γ L z hd hi j I H q hq _ he τ _ r w hn hw hs
  have ray := fun r ↦ positionRay_iff (r := r) hd.rows.rounding
  have extraction : Batching.Extracts D I L H q ε c := by
    intro s hlist hpos
    obtain ⟨b,hb,hne,hsize,hgood⟩ :=
      he s hpos (fun r hr ↦ ⟨(ray r).mp (hlist r hr).1,(hlist r hr).2⟩)
    exact ⟨b,hb,hne,hsize,fun r hr ↦ hgood r ((ray r).mp hr)⟩
  exact h D F γ L z hd hi j I H q hq extraction r w
    ⟨hn,fun i hp ↦ (ray _).mpr (hs i hp).1,hw⟩ (fun i hp ↦ (hs i hp).2)

end GroupOptimization.TrimodularIP
