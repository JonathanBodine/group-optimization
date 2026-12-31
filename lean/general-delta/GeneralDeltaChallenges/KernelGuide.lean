import GeneralDeltaChallenges.Guided

/-!
# A comparison supplied on the original rows

This variant of the reduction in 9e0a563e0a7abc2f asks for an explicit TU
matrix on the row labels. The comparison is over the rationals. The
program has to respect the original dimension-only time bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open GroupSFM.Machine GroupConstrainedIP Module

structure KernelGuide (k a : ℕ) (I : Instance) {h : ℕ}
    (T : Matrix (Fin h) (Fin I.m) ℤ) : Prop where
  basis : LinearIndependent ℚ (overQ T).row
  tu : T.IsTotallyUnimodular
  near : Binary.distance I.kernel (Cap.rowSpace T) ≤ k
  excess : finrank ℚ ↥(I.kernel ⊔ Cap.rowSpace T) ≤ h + a

def WithGuide (Δ k a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (I : Instance) {h : ℕ} (T : Matrix (Fin h) (Fin I.m) ℤ),
    I.Promised Δ → KernelGuide k a I T →
    Solves q d e (I.m + I.n) (.pair I.input (.integerMatrix T)) I.Correct

def GuideTransfer : Prop :=
  ∀ Δ k a, 1 ≤ Δ → Pricing.GuidedAt Δ Δ k a → WithGuide Δ k a

def OneGainIP : Prop :=
  ∀ Δ k, 1 ≤ Δ → WithGuide Δ k 1

/-- A program producing some valid comparison is sufficient. Neither a
canonical representation nor a fixed number of comparison rows is required. -/
def GuideFinder (Δ k a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ →
    Runs q d e (I.m + I.n) I.input (fun v ↦
      ∃ (h : ℕ) (T : Matrix (Fin h) (Fin I.m) ℤ), v = .integerMatrix T ∧ KernelGuide k a I T)

def GuideRoute : Prop :=
  (∀ Δ : ℕ, 4 ≤ Δ → ∃ k a, GuideFinder Δ k a ∧
    Gain.TUSplitting a (Gain.gainBound Δ k a)) → GeneralDelta

end GroupOptimization.GeneralDeltaIP
