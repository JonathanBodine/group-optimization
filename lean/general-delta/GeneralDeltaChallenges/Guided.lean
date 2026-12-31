import GeneralDeltaChallenges.Supplied

/-! # The equation interface of Paper II with an explicit comparison

Only the comparison matrix is appended to the usual input. There is
no additional seed. The price is given by the usual fraction arrays
with unit denominators. No bound is imposed on its numerators.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM.Machine GroupConstrainedIP Module

structure Guided (D g k a : ℕ) (J : Center.Data) {h : ℕ}
    (T : Matrix (Fin h) (Fin J.n) ℤ) : Prop where
  full : LinearIndependent ℚ (overQ J.sys.T).row
  cap : Cap.rho (Cap.rowSpace J.sys.T) ≤ D
  order : J.L.m ≤ g
  pins : BinaryBounds J
  integral : ∀ i, J.c.den i = 1
  basis : LinearIndependent ℚ (overQ T).row
  tu : T.IsTotallyUnimodular
  near : Binary.distance (Cap.rowSpace J.sys.T) (Cap.rowSpace T) ≤ k
  excess : finrank ℚ ↥(Cap.rowSpace J.sys.T ⊔ Cap.rowSpace T) ≤ h + a

def GuidedAt (D g k a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (J : Center.Data) {h : ℕ}
    (T : Matrix (Fin h) (Fin J.n) ℤ), Guided D g k a J T →
      Solves q d e (J.size + J.input.width) (.pair J.input (.integerMatrix T)) J.problem.Correct

def GuidedTransfer : Prop :=
  ∀ D g k a, Gain.SuppliedAt D g k a → GuidedAt D g k a

def GuidedOne : Prop :=
  ∀ D g k, 0 < D → GuidedAt D g k 1

end GroupOptimization.GeneralDeltaIP.Pricing
