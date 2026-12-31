import GeneralDeltaChallenges.Main

/-! # Verifying an infeasibility tag by deterministic re-execution -/

namespace GroupOptimization.GeneralDeltaIP

open IP GroupSFM.Machine GroupConstrainedIP Matrix Polyhedra

/-- The two bits in Paper II's output for infeasibility are supplied to
the checker as a fixed-size certificate. -/
def certificate (b : Bool × Bool) : Value := .pair (.bit b.1) (.bit b.2)

/-- Project the instance, execute q, and inspect its first output bit.
Reject if that bit or either of the two supplied bits is true. -/
def replayCode (q : ICode) : ICode :=
  let fst := ICode.rational (.prim .fst)
  let snd := ICode.rational (.prim .snd)
  let or := ICode.rational (.prim .or)
  (((fst.comp q).comp fst).pair (snd.comp or)).comp or |>.comp (.rational (.prim .not))

/-- Rerunning the very same solver verifies the certificate within strongly
polynomial bounds. All four possible two-bit messages are covered. -/
def ReplayableAt (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e d' e' : ℕ), ∀ I : Instance, I.Promised Δ →
    Solves q d e (I.m + I.n) I.input I.Correct ∧
    ∀ b : Bool × Bool,
      Runs (replayCode q) d' e' (I.m + I.n) (.pair I.input (certificate b)) fun out ↦
        ∃ ok : Bool, out = .bit ok ∧
          (ok = true ↔ b = (false,false) ∧ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b)

end GroupOptimization.GeneralDeltaIP
