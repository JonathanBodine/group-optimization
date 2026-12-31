import GeneralDeltaChallenges.SceneryFrontier
import GeneralDeltaIP.SceneryWindow.Results
import GeneralDeltaIP.SceneryFar.Results
import GeneralDeltaIP.SceneryPin.Results

/-! # Factoring the retained labels along a frontier -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open ReturnTest

theorem keep : Keep := by
  intro E A B P R
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have off : i.val ∉ R := fun hit ↦ i.property (Or.inr hit)
      exact (off ((show i.val = j.val from h).symm ▸ j.property)).elim
    · have off : j.val ∉ R := fun hit ↦ j.property (Or.inr hit)
      exact (off ((show i.val = j.val from h) ▸ i.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  intro e he
  by_contra miss
  have off : e ∉ R := fun h ↦ he ⟨.inr ⟨e,h⟩,rfl⟩
  have out : e ∈ outside A B P R := fun h ↦ h.elim miss off
  exact he ⟨.inl ⟨e,out⟩,rfl⟩

theorem factor : Factor := by
  intro E V M N G S p A B P c D q R win collapse frontier
  obtain ⟨sub,fixed,roots⟩ := windowFix win collapse
  rw [actual,← shorePin collapse S p sub fixed roots]
  exact separator (reroute G c) S D p q Subtype.val Subtype.val frontier.far frontier.near
    (fun i ↦ Set.disjoint_left.mp frontier.off i.property) frontier.roots

end GroupOptimization.GeneralDeltaIP.Scenery
