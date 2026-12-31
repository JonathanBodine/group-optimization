import GeneralDeltaChallenges.SampleSeries

/-! # The two marginals of an ordered sample agree -/

namespace GroupOptimization.GeneralDeltaIP.Sample

open Filter

theorem Series.triple {X : Type} (G : Series X) {p : X × X → Prop}
    (h : ∀ᶠ z in G.pair, p z) : ∃ x y z, p (x,y) ∧ p (x,z) ∧ p (y,z) := by
  obtain ⟨f,hit⟩ := G.spread h 3
  exact ⟨f 0,f 1,f 2,hit 0 1 (by decide),hit 0 2 (by decide),hit 1 2 (by decide)⟩

theorem project : Project := by
  intro X G p
  have left : (∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.1 := Iff.rfl
  refine ⟨left,left.trans ?_⟩
  constructor
  · intro h
    by_contra bad
    have miss : ∀ᶠ z : X × X in G.pair, ¬p z.2 := Ultrafilter.eventually_not.mpr bad
    obtain ⟨_,_,_,xy,_,yz⟩ := G.triple (h.and miss)
    exact xy.2 yz.1
  intro h
  by_contra bad
  have miss : ∀ᶠ z : X × X in G.pair, ¬p z.1 := Ultrafilter.eventually_not.mpr bad
  obtain ⟨_,_,_,xy,_,yz⟩ := G.triple (h.and miss)
  exact yz.2 xy.1

theorem stable : Stable := by
  intro X I _ G f
  by_contra bad
  have avoid : ∀ᶠ x in G, ∀ i, f x ≠ i :=
    eventually_all.mpr fun i ↦ Ultrafilter.eventually_not.mpr fun h ↦ bad ⟨i,h⟩
  obtain ⟨x,h⟩ := avoid.exists
  exact h (f x) rfl

end GroupOptimization.GeneralDeltaIP.Sample
