import GeneralDeltaChallenges.RolesLines
import GeneralDeltaIP.SampleLists.Results

namespace GroupOptimization.GeneralDeltaIP.Roles

open Sample Timed

theorem smallChange : SmallChange := by
  intro X h k A P obs i j eq
  have compare (r s c d : Role A) (rs : same r s) (cd : same c d) :
      P.upper r c = P.upper s d ∧ P.lower r c = P.lower s d ∧
      ∀ b, reading P.inner r c b = reading P.inner s d b := by
    unfold same at rs cd
    have pair := both A.G (rs.and cd)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨z, ⟨⟨hr, _⟩, _, hc⟩, left, right⟩ :=
        (pair.and ((obs.above r c false).and (obs.above s d false))).exists
      rw [← left, ← right, hr, hc]
    · obtain ⟨z, ⟨⟨_, hc⟩, hr, _⟩, left, right⟩ :=
        (pair.and ((obs.below r c false).and (obs.below s d false))).exists
      rw [← left, ← right, hr, hc]
    · intro b
      obtain ⟨x, ⟨hr, hc⟩, left, right⟩ :=
        ((rs.and cd).and ((obs.diag r c b).and (obs.diag s d b))).exists
      rw [← left, ← right, hr, hc]
  have refl (r : Role A) : same r r := Filter.Eventually.of_forall fun _ ↦ rfl
  exact ⟨fun c ↦ compare i j c c eq (refl c), fun r ↦ compare r r i j (refl r) eq⟩

end GroupOptimization.GeneralDeltaIP.Roles
