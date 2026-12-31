import GeneralDeltaChallenges.QuotientPieces
import GeneralDeltaIP.DeviceColour.Basic
import GeneralDeltaIP.DeviceSplit.Expose

/-! # A quotient frame on connected equation blocks -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Block Device

theorem frameOn : FrameOn := by
  intro E M C _ _ _ U t s f clean h
  have list := h.list
  refine ⟨list.blocks,list.blockMap,?_,list.live,list.distinct,?_⟩
  · intro i
    rcases list.shape i with good | two
    · exact good
    left
    intro j hj k hk
    obtain ⟨x,hx,sub,read⟩ := list.witness j
    obtain ⟨y,hy,sub',read'⟩ := list.witness k
    rw [show s j = i from hj] at sub
    rw [show s k = i from hk] at sub'
    obtain ⟨e,he⟩ := Function.ne_iff.mp hx.2.1
    have comp : Clique.Component (equations (product U t) f) (t ⁻¹' {i}) := by
      have eq := clean e
      rw [show t e = i from sub he] at eq
      rw [equations,h.zero]
      exact eq
    exact Colour.unique list comp Set.Subset.rfl two hj hk
      ⟨x,hx,sub,read⟩ ⟨y,hy,sub',read'⟩
  intro j
  obtain ⟨x,hx,sub,read⟩ := list.witness j
  exact ⟨_,sub,exposeWord _ _ _ _ hx read⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice
