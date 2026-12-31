import GeneralDeltaChallenges.Arms

/-! # Combining a low tag with high motion on the same side -/

namespace GroupOptimization.GeneralDeltaIP.Packing

def MixedLabels : Prop :=
  ∀ {G : Type} [AddCommGroup G] (A : Arm G), A.Quiet →
    ∀ (m : ℕ) (t s : Transfer), Root t → A.High m t → Tiny s →
    ∀ (i : ℤ), |i| + 2 ≤ (m : ℤ) → ∀ (a b : G) (v w : ℤ),
      A.Attains s a v → A.Attains (i • t) b w →
      ∃ c, A.Attains (s + i • t) c (v+w) ∧ c - (a+b) ∈ A.privateGroup

end GroupOptimization.GeneralDeltaIP.Packing
