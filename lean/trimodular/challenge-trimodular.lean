import TrimodularChallenges.Main

/-!
# Challenge · A Strongly Polynomial Algorithm for Trimodular Integer Programming

Prove `GroupOptimization.TrimodularIP.Trimodular`. The definitional equality
below checks its entire execution contract against Paper II's integer machine.
There is no proof of the challenge hidden in this statement file.
-/

open GroupOptimization GroupOptimization.TrimodularIP GroupOptimization.IP
open GroupOptimization.GroupSFM.Machine

/-- Theorem 1.1 (thm:main). One program for arbitrary dimensions. Each run
must satisfy both resource bounds and return a correct maximization answer. -/
def challengeTrimodular : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : TrimodularIP.Instance, RankMinors I.A 3 →
    ∃ t out, IExec q I.input t out ∧ t.calls = 0 ∧
      t.time ≤ 1 * (I.m + I.n + 2)^d ∧
      t.bits ≤ 1 * (I.m + I.n + I.input.width + 2)^e ∧
      ∃ a : Answer I.n, out = .ipAnswer a ∧ I.Correct a

/-- The public expansion is definitionally the statement of Theorem 1.1. -/
theorem challengeTrimodular_eq : challengeTrimodular = TrimodularIP.Trimodular := rfl

#print GroupOptimization.IP.RankMinors
#print GroupOptimization.TrimodularIP.Instance.Correct
#print challengeTrimodular
#print axioms challengeTrimodular
#print axioms challengeTrimodular_eq
