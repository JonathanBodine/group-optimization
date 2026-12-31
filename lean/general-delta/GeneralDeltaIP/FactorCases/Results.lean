import GeneralDeltaChallenges.FactorCases
import GeneralDeltaIP.CapRecursion.Choice

/-! # Dispatching on the orientation bit of a reported frame -/

namespace GroupOptimization.GeneralDeltaIP.Terminals

theorem factorCases : FactorCases := by
  intro direct dual q C pos g
  refine Gain.Cut.weaken ?_ (Gain.Cut.choicePrice _ _ C g
    (direct q C pos g) (dual q C pos g))
  rintro n L y cap ⟨p,F,z,ok,space,data,eq⟩
  refine ⟨cap,?_⟩
  cases p with
  | false => exact .inl ⟨_,eq,F,z,ok,space,data,rfl⟩
  | true => exact .inr ⟨_,eq,F,z,ok,space,data,rfl⟩

end GroupOptimization.GeneralDeltaIP.Terminals
