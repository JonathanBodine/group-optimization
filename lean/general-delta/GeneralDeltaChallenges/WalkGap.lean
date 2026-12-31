import GeneralDeltaChallenges.WalkLP

/-! # Finding cheap stable sets from the compact certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open WalkLP

def PaidGap : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (r : ℕ),
    Pack G A r → Supported G A w → ∀ Z, (model G A w).Cert Z →
      ∃ S ⊆ A, Independent G S ∧
        (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤ 32 * r * ∑ z, amount Z z

end GroupOptimization.GeneralDeltaIP.Stable
