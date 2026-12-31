import GeneralDeltaIP.FlowEquality.Propagation
import GeneralDeltaIP.FlowEquality.Large

/-! # Character separation for the exterior with two classes of ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset GainGraphs Wick
open scoped Classical

theorem portCut : PortCut := by
  intro p h
  let n := 16*h*h
  let b := guardCost (n + 2*stockBound n p + p) p
  refine ⟨b + (2*n+4) + p,?_⟩
  intro V I G _ _ _ _ w f γ τ H size pack sep leaves detect sub a ha
  by_contra missing
  obtain ⟨j,P,⟨g,hg,ne⟩,len,eq⟩ := missingComparison f γ τ H size sub ⟨a,ha,missing⟩
  have big (d : Bool) : 2*n+4 < (principal (response f γ τ 1) d).rank := by
    have := large pack detect d
    omega
  have enough (d : Bool) : 8*h*h < (principal (response f γ τ 1) d).rank := by
    have e : n = 2*(8*h*h) := by unfold n; ring
    have := big d
    omega
  obtain ⟨s,ns,rank⟩ := responseRank (response f γ τ) 1 j P
    (by rwa [AddChar.card_eq]) len eq enough
  obtain ⟨δ,basis⟩ := basis_exists V I
  have fixed := scaleFixed f γ τ j s δ basis ns rank (big false)
  obtain ⟨X,lim,m,law⟩ := transmission f γ τ j s δ basis ns fixed pack sep leaves rank
  have small : X.card ≤ b := lim
  exact ne (propagation f γ τ j X s m ns law g ((detect X (by omega)).2 hg))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
