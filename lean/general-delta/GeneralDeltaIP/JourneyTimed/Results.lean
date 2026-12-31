import GeneralDeltaChallenges.JourneyTimed
import GeneralDeltaIP.JourneyFollow.Results
import GeneralDeltaIP.CompletePorts.Arcs

/-! # Rerouting a linkage along tight arcs -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open DirectedPaths
open scoped Classical

theorem rerouteOf (permute : Permute) (price : Price) (keepPrice : KeepPrice) :
    Reroute := by
  intro V _ n D S T H L start finish
  have sc : S.card = n := start ▸ Flow.LinkCover.starts_card L
  have tc : T.card = n := finish ▸ Flow.LooseCover.ends_card L
  obtain ⟨ρ,bij,ok,_⟩ := permute D S T n L start finish
  obtain ⟨σ,a,b,h⟩ := price D S T H ⟨ρ,bij,ok⟩
  obtain ⟨Q,left,right,arc⟩ := follow D S T n σ sc tc h.bij h.ok
  obtain ⟨τ,perm,valid,used,fixed⟩ := permute D S T n Q left right
  have again : Prices D S T H τ a b := by
    apply keepPrice h perm valid
    intro x
    by_cases ht : x ∈ T
    · simp [cost,ht]
    rcases used x ht with eq | edge
    · rw [← eq]
      simp [cost,ht,fare]
      split <;> omega
    rw [(arc edge).2.2]
  let u (x : V) := if x ∈ S then b x else a x
  let v (x : V) := if x ∈ T then u x else b x
  have along (x y : V) (edge : Q.arcGraph.Adj x y) :
      u y - v x = fare H x y := by
    obtain ⟨ht,hs,eq⟩ := arc edge
    have tight := h.tight x
    rw [eq] at tight
    simpa only [u,v,cost,ite_eq_right ht,ite_eq_right hs] using tight
  refine ⟨Q,u,v,left,right,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases ht : x ∈ T
    · simp [v,ht]
    by_cases hs : x ∈ S
    · simp [v,u,ht,hs]
    have bound := h.bound x x (Or.inr ⟨ht,hs,Or.inl rfl⟩)
    simpa [v,u,ht,hs,cost,fare,sub_nonpos] using bound
  · intro x jump
    by_contra miss
    have tight := again.tight x
    rw [fixed x miss] at tight
    have same : a x = b x := sub_eq_zero.mp (by simpa [cost,fare] using tight)
    simp [v,u,same] at jump
  · intro x y ht hs edge free
    have bound := h.bound x y (Or.inr ⟨ht,hs,Or.inr edge⟩)
    simpa [v,u,ht,hs,cost,fare,free,sub_nonpos] using bound
  · intro x y edge
    apply sub_nonneg.mp
    rw [along x y edge,fare]
    split <;> omega
  intro x y edge paid
  apply sub_pos.mp
  rw [along x y edge]
  simp [fare,(Flow.LinkCover.next_of_arc edge).2,paid]

end GroupOptimization.GeneralDeltaIP.Journey
