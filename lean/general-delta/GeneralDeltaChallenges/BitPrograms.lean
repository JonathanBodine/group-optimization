import GeneralDeltaChallenges.Main

/-! # Uniform computation parameterized by encoded input size -/

namespace GroupOptimization.GeneralDeltaIP

open GroupSFM.Machine GroupConstrainedIP

/-- A program on encoded inputs with time and width bounded in words plus bit width. -/
def BitRun {Ω : Type} (x : Ω → Value) (accept : Ω → Value → Prop) :=
  ∃ (q : ICode) (d e : ℕ), ∀ i, Runs q d e ((x i).words + (x i).width) (x i) (accept i)

def BitData {Ω : Type} (x y : Ω → Value) := BitRun x (fun i v ↦ v = y i)

end GroupOptimization.GeneralDeltaIP
