import GeneralDeltaChallenges.RowProfiles
import Mathlib.Data.Finset.Powerset

/-! # Minimal generators for upward closed sets of row profiles -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

instance {V : Type} [DecidableEq V] (R : Finset (Finset V)) (v x : V) :
    Decidable (higher R v x) := by unfold higher; infer_instance

/-- All points in the union of the rows having the same incident rows as v. -/
def profile {V : Type} [DecidableEq V] (R : Finset (Finset V)) (v : V) :=
  (sky R).filter fun x ↦ higher R v x ∧ higher R x v

def ProfileBasis : Prop :=
  ∀ {V : Type} [DecidableEq V] {R : Finset (Finset V)} {S : Finset V}, Up R S →
    ∃ J ⊆ S,
      (∀ x ∈ S, ∃ j ∈ J, higher R j x) ∧
      (∀ j ∈ J, ∀ k ∈ J, higher R j k → j = k) ∧
      (∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x) ∧
      (∀ U, Up R U → U ⊆ S → ∀ A ⊆ J,
        Up R (S \ A.biUnion (profile R)) ∧ (U ⊆ S \ A.biUnion (profile R) ↔ Disjoint A U)) ∧
      (∀ U, Up R U → (S ⊆ U ↔ J ⊆ U))

end GroupOptimization.GeneralDeltaIP.PolyHit
