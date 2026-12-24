import TrimodularChallenges.ColorsGeometry
import TrimodularIP.Representatives.SignedSupportContract
import TrimodularIP.Representatives.K4Complete

/-! # Lemmas 4.2 and 4.4 in the public vocabulary -/

namespace GroupOptimization.TrimodularIP
open Representatives

theorem exteriorDescent : ExteriorDescent := by
  intro ι κ _ _ T p h x y z a b W₀ s S
  obtain ⟨hn,k,hk,hd,hc⟩ :=
    descendingToExteriorProjection s.tu s.modulus s.bound s.toSplit.1 s.cover
  refine ⟨hn,k,hk,fun v hv ↦ ?_,hc⟩
  simpa only [dot_hide hk] using hd v hv

theorem oppositeSignRestriction : OppositeSignRestriction := by
  intro ι κ _ _ T a b q r ht hq hr hp hn
  obtain ⟨S,ha,hb,h3,P,h⟩ := squareRestrictionByMinor (.of_null ht) hq hr hp hn
  exact ⟨S,ha,hb,h3,P,h.inj,h.onto,h.left,h.right,h.rows,
    h.corner00,h.corner10,h.corner01,h.corner11⟩

end GroupOptimization.TrimodularIP
