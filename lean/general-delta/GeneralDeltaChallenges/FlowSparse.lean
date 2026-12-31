import GeneralDeltaChallenges.FlowGap

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

def Sparse : Prop :=
  ∀ (b : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) →
    ∃ (m : Ω → ℕ) (w : ∀ i, Fin (m i) → (J i).Word),
      BitData src (fun i ↦ .vec (m i) fun j ↦ (J i).keys (w i j)) ∧
      ∀ i (y : (J i).Word), (univ.filter fun j ↦ y j ≠ (J i).x j).card ≤ b → ∃ j, w i j = y

end GroupOptimization.GeneralDeltaIP.Flow.Tables
