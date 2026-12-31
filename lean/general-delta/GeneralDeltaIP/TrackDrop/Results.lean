import GeneralDeltaChallenges.TrackQuotient

/-! # Descending stars and independent switches through a ground contraction -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Switch Function

theorem dropStar : DropStar := by
  intro E V F W J a z q l r t onto graph star
  refine ⟨fun j ↦ ?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := star.1 j
    exact ⟨q v,hv⟩
  · intro j w flat u hu v hv
    obtain ⟨u,rfl⟩ := onto u
    obtain ⟨v,rfl⟩ := onto v
    refine star.2.1 j (w ∘ q) ?_ u hu v hv
    intro e ha hz
    change q (a e) ∈ t ⁻¹' {j} at ha
    change q (z e) ∈ t ⁻¹' {j} at hz
    change w (q (a e)) = w (q (z e))
    by_cases same : q (a e) = q (z e)
    · rw [same]
    obtain ⟨i,⟨left,right⟩|⟨left,right⟩⟩ := graph.2.2 e same
    · rw [left,right]
      exact flat i (left ▸ ha) (right ▸ hz)
    rw [left,right]
    exact (flat i (right ▸ hz) (left ▸ ha)).symm
  intro j
  obtain ⟨e,hit⟩ := star.2.2 j
  change (t (q (a e)) = some j ∧ t (q (z e)) = none) ∨
    (t (q (a e)) = none ∧ t (q (z e)) = some j) at hit
  have diff : q (a e) ≠ q (z e) := by
    intro eq
    rw [eq] at hit
    rcases hit with ⟨h,k⟩|⟨k,h⟩ <;> exact Option.some_ne_none _ (h.symm.trans k)
  obtain ⟨i,⟨left,right⟩|⟨left,right⟩⟩ := graph.2.2 e diff
  · rw [left,right] at hit
    exact ⟨i,hit⟩
  rw [left,right] at hit
  exact ⟨i,hit.elim (fun h ↦ .inr h.symm) (fun h ↦ .inl h.symm)⟩

theorem dropGuard : DropGuard := by
  intro E V F W a z q l r X S o h shrink graph dis guard R J _ _ size x g inj sub
  obtain ⟨p,back⟩ := shrink.1.hasRightInverse
  have inside : Set.range (p ∘ x) ⊆ X := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,eq⟩ := sub (Set.mem_range_self i)
    have off : v ∈ Sᶜ := Set.disjoint_left.mp dis hv
    have same := shrink.2.2 v off (p (x i)) ((back _).trans eq.symm)
    rwa [Function.comp_apply,same]
  obtain ⟨t,move⟩ := guard size (p ∘ x) g (back.injective.comp inj) inside
  refine ⟨t ∘ p,fun b ↦ ?_⟩
  obtain ⟨u,star,ground,fixed,chosen⟩ := move b
  have lift : (u ∘ p) ∘ q = u := by
    funext v
    change u (p (q v)) = u v
    by_cases hv : v ∈ S
    · have hp := (shrink.2.1 _).mp ((back _).trans ((shrink.2.1 v).mpr hv))
      rw [ground _ hp,ground _ hv]
    rw [shrink.2.2 v hv _ (back _)]
  refine ⟨u ∘ p,dropStar a z q l r _ shrink.1 graph (by rw [lift]; exact star),?_,chosen⟩
  intro v off
  apply fixed
  rintro ⟨i,eq⟩
  exact off ⟨i,back.injective eq⟩

end GroupOptimization.GeneralDeltaIP.Tracks
