import GeneralDeltaChallenges.ProfileBasis
import GeneralDeltaChallenges.MixedDifference
import GeneralDeltaChallenges.Cumulative

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

def ProfileCones : Prop :=
  ∀ {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
    {B : Finset V} {u : I → V},
    Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) →
    Up (rows L F) B → (∀ i, u i ∈ B) →
    (∀ i j, higher (rows L F) (u i) (u j) → i = j) →
    ∃ (O : Finset V) (D : I → Finset V),
      O ⊆ B ∧ Apart univ D ∧
      (∀ i, u i ∈ D i ∧ D i ⊆ B ∧ Disjoint O (D i) ∧
        cell (higher (rows L F)) (D i) (u i) = profile (rows L F) (u i)) ∧
      ∀ v : I → V, (∀ i, v i ∈ D i ∧ higher (rows L F) (v i) (u i)) →
      ∀ A : Finset I,
        let S := B \ (O ∪ A.biUnion fun i ↦ cone (higher (rows L F)) (D i) (v i))
        S ∈ L ∧ F B - ((Fintype.card I : ℚ)^2 + Fintype.card I)*M ≤ F S

end GroupOptimization.GeneralDeltaIP.PolyHit
