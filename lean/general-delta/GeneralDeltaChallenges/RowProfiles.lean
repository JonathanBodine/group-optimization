import GeneralDeltaChallenges.ScaleHit
import Mathlib.Data.Finset.Max

/-! # Membership profiles of minimal positive sets -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V : Type} [DecidableEq V]

/-- The inclusion-minimal positive members. -/
def rows (L : Finset (Finset V)) (F : Finset V → ℚ) :=
  L.filter fun X ↦ 0 < F X ∧ ∀ Y ∈ L, Y ⊂ X → F Y ≤ 0

def sky (R : Finset (Finset V)) := R.biUnion id

/-- Every row containing `x` contains `y`. -/
def higher (R : Finset (Finset V)) (x y : V) := ∀ S ∈ R, x ∈ S → y ∈ S

def Up (R : Finset (Finset V)) (A : Finset V) :=
  A ⊆ sky R ∧ ∀ x ∈ A, ∀ y, higher R x y → y ∈ A

def outside (R : Finset (Finset V)) (v : V) := sky (R.filter (v ∉ ·))

def RowProfiles : Prop :=
  ∀ {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}, Reward L F →
    (∀ S ∈ L, 0 < F S → ∃ X ∈ rows L F, X ⊆ S) ∧
    (∀ T ⊆ rows L F, Up (rows L F) (sky T) ∧ sky T ∈ L ∧ 0 ≤ F (sky T)) ∧
    (∀ A, Up (rows L F) A → A ∈ L)

end GroupOptimization.GeneralDeltaIP.PolyHit
