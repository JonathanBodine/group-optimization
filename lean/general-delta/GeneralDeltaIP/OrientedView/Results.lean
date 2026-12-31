import GeneralDeltaChallenges.OrientedView
import GeneralDeltaIP.SampleProject.Results

/-! # Marginals, reversal and readings of oriented samples -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Sample

theorem marginal : Marginal := by
  intro X G b p
  cases b
  · exact project G p
  · exact (project G p).symm

theorem bothView {X : Type} (G : Series X) (b : Bool) {p : X → Prop}
    (e : ∀ᶠ x in G.one, p x) : ∀ᶠ z : X × X in view G b, p z.1 ∧ p z.2 :=
  ((marginal G b (p := p)).1.mp e).and ((marginal G b (p := p)).2.mp e)

theorem reverse : Oriented.Reverse := by
  intro X G b p
  cases b <;> rfl

theorem realize : Oriented.Realize := by
  intro X G b p h
  cases b
  · exact G.spread h
  · intro n
    obtain ⟨f, good⟩ := G.spread (p := fun z ↦ p z.swap) h n
    exact ⟨fun i ↦ f i.rev, fun _ _ lt ↦ good _ _ (Fin.rev_lt_rev.mpr lt)⟩

theorem watch : Watch := by
  intro X h k A P obs b i j a
  unfold Roles.observes at obs
  cases b
  · exact (obs.above i j a).and (obs.below i j a)
  · exact (obs.below i j a).and (obs.above i j a)

end GroupOptimization.GeneralDeltaIP.Oriented
