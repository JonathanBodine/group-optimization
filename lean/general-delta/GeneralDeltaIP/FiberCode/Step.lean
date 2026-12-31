import GeneralDeltaIP.FiberCode.Call
import GeneralDeltaIP.Cutting.Results

/-! # Interface for one iteration on an encoded list of cutting words -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine

def WordList.encode {n : ℕ} (xs : List (Fin n → ℤ)) : Value :=
  .integerMatrix (Matrix.of fun i : Fin xs.length ↦ xs.get i)

/-- A false tag carries the threshold decision. A true tag carries the
next word, with its contribution to the progress invariant. -/
def stepReply (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)
    (xs : List (Fin J.n → ℤ)) (out : Value) : Prop :=
  (∃ b : Bool, out = .pair (.bit false) (.bit b) ∧ (b = true ↔ J.lower I c V)) ∨
  ∃ x : Fin J.n → ℤ, out = .pair (.bit true) (.integerVector x) ∧
    Oracles.Stored J.fiber I J.S c (x :: xs)

end GroupOptimization.GeneralDeltaIP.Gain
