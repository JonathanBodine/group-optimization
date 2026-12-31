import GeneralDeltaChallenges.Main

/-!
# Challenge · Strongly polynomial integer programming for every fixed Δ

Prove `GroupOptimization.GeneralDeltaIP.GeneralDelta`. Here is the same goal
with the determinant promise, input, output and execution bounds expanded.
The equality below identifies the statement. It does not solve the challenge.
-/

open GroupOptimization GroupOptimization.GeneralDeltaIP GroupOptimization.IP
open GroupOptimization.GroupSFM.Machine GroupOptimization.Polyhedra Matrix

def challengeGeneralDelta : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ →
    ∃ (q : ICode) (d e : ℕ), ∀ I : GeneralDeltaIP.Instance,
      ((overQ I.A).rank = I.n ∧
        ∀ rows : Fin I.n → Fin I.m, (I.A.submatrix rows id).det.natAbs ≤ Δ) →
      let input := Value.pair (.integerMatrix I.A)
        (.pair (.integerVector I.b) (.integerVector I.c))
      ∃ t out, IExec q input t out ∧ t.calls = 0 ∧
        t.time ≤ 1 * (I.m + I.n + 2)^d ∧
        t.bits ≤ 1 * (I.m + I.n + input.width + 2)^e ∧
        ∃ a : Answer I.n, out = .ipAnswer a ∧
          match a with
          | .infeasible => ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b
          | .optimal x => I.A *ᵥ x ≤ I.b ∧
              ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b → I.c ⬝ᵥ y ≤ I.c ⬝ᵥ x
          | .unbounded x d => I.A *ᵥ x ≤ I.b ∧ I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d

theorem challengeGeneralDelta_eq : challengeGeneralDelta = GeneralDeltaIP.GeneralDelta := rfl

#print challengeGeneralDelta
#print axioms challengeGeneralDelta
#print axioms challengeGeneralDelta_eq
