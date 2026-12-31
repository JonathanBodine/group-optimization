import GeneralDeltaChallenges.CliqueRegion

/-! # A reusable selection step for low-degree incidence graphs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

def ChooseRegion : Prop :=
  ∀ k t s : ℕ, 1 ≤ k → ∃ n : ℕ, 5 ≤ n ∧
    ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (R : Set M)
      (H : Fin k → Net (M ⊕ C)) (L : Fin n → Set (M ⊕ C)),
    (∀ i, (T i).ncard ≤ 3) → (∀ i, T i ⊆ R) → (∀ β, Parallel (stars T) (H β)) →
    Full (stars T) L → (∀ β, ¬ Extra (H β) t) →
    ∃ (Y : Set M) (B : Set (M ⊕ C)) (a : Fin s ↪o Fin n),
      Y ⊆ R ∧ Y.ncard ≤ 3*(k*(8*t)) ∧ B ⊆ retained Y ∧ Closed (stars T) (retained Y) B ∧
      (∀ β, ∃ p, Balanced (H β) B p) ∧ (∀ i, L (a i) ⊆ retained Y) ∧
      Full (stars T) (fun i ↦ L (a i) ∩ B)

end GroupOptimization.GeneralDeltaIP.Clique
