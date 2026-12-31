import GeneralDeltaChallenges.FlowSparse

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

def CutPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G),
    (∀ u, u < r → FixedPrice u e) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ (J i).input e) → (∀ i, (J i).Ready r) →
      ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
        BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
        ∀ i, (yes i → (J i).feasible (y i)) ∧
          ∀ z, (J i).optimal z → (J i).excess z < 2 * (J i).q.R →
            yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

end GroupOptimization.GeneralDeltaIP.Flow.Tables
