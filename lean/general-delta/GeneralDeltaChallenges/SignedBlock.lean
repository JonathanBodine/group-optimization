import GeneralDeltaChallenges.ReadingProgram
import GeneralDeltaChallenges.FindDisplay

/-! # Finding a comparison from a nearby signed reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

/-- The display contains only the raw signed incidence matrix of the nearby space. -/
def nearMatrix (D k : ℕ) : Encoding := fun N X z ↦
  ∃ Y, supplied D N Y z ∧ Binary.distance X Y ≤ k

def SignedBlock : Prop :=
  ∀ D k, ConvertAt (nearMatrix D k) (nearby false (supplied D) D k) D

end GroupOptimization.GeneralDeltaIP.Gain.Reading
