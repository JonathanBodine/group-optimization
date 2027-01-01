import GeneralDeltaChallenges.AstraMain

/-!
# Challenge · Theorem 1.1 of A Strongly Polynomial Algorithm for Δ-Modular Integer Programming

The goal is `GroupOptimization.GeneralDeltaIP.Astra.LabelledIP`. Here the
rank-order minors, group bound, output conditions and running time are
written out explicitly. The equality at the end identifies the goal.
-/

open GroupOptimization GroupOptimization.GeneralDeltaIP GroupOptimization.IP
open GroupOptimization.GroupSFM.Machine GroupOptimization.Polyhedra Matrix

def challengeGeneralDelta : Prop :=
  ∀ Δ g : ℕ, 1 ≤ Δ → 1 ≤ g →
    ∃ (q : ICode) (d e : ℕ), ∀ I : Astra.Labelled,
      ((∀ r : ℕ, r = (overQ I.A).rank →
        ∀ (rows : Fin r → Fin I.m) (cols : Fin r → Fin I.n),
          (I.A.submatrix rows cols).det.natAbs ≤ Δ) ∧ I.L.m ≤ g) →
      let input := Value.pair (.pair (.idx 1) (.rat 1)) (.pair I.L.input
        (.pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.fractions I.c))))
      ∃ t out, IExec q input t out ∧ t.calls = 0 ∧
        t.time ≤ 1 * (I.m + I.n + 2)^d ∧
        t.bits ≤ 1 * (I.m + I.n + input.width + 2)^e ∧
        ∃ a : Answer I.n, out = .ipAnswer a ∧
          match a with
          | .infeasible => ∀ x : Vec ℤ I.n, ¬ (I.A *ᵥ x ≤ I.b ∧ evaluate I.L.γ x = I.L.r)
          | .optimal x => (I.A *ᵥ x ≤ I.b ∧ evaluate I.L.γ x = I.L.r) ∧
              ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b ∧ evaluate I.L.γ y = I.L.r →
                evaluate I.c.val y ≤ evaluate I.c.val x
          | .unbounded x w => (I.A *ᵥ x ≤ I.b ∧ evaluate I.L.γ x = I.L.r) ∧
              I.A *ᵥ w ≤ 0 ∧ 0 < evaluate I.c.val w ∧ evaluate I.L.γ w = 0

theorem challengeGeneralDelta_eq : challengeGeneralDelta = Astra.LabelledIP := rfl

#print challengeGeneralDelta
#print axioms challengeGeneralDelta
#print axioms challengeGeneralDelta_eq
