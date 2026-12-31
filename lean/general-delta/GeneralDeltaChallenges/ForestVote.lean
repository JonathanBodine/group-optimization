import GeneralDeltaChallenges.ForestPaths

/-! # Factoring the signs of retained pieces by a three-chart vote -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

abbrev View := Fin 3
def polarity (x : ℚ) := x = 1 ∨ x = -1
def many (R : View → Prop) := (R 0 ∧ R 1) ∨ (R 0 ∧ R 2) ∨ (R 1 ∧ R 2)

def vote (a : View → ℚ) := (a 0 + a 1 + a 2 - a 0 * a 1 * a 2) / 2

def chooseRow (A : View → V → ℚ) (f : V → V) (t : V) :=
  vote fun i ↦ A i t * A i (f t)

def disagree (A : View → V → ℚ) (b : View → ℚ) (R : View → Prop) :=
  {t : V | ∃ i, R i ∧ ∃ j, R j ∧ A i t * b i ≠ A j t * b j}

def Match (A : View → V → ℚ) (f : V → V) (b : View → ℚ) (R : View → Prop) (S : Set V) :=
  ∃ x, polarity x ∧ ∀ i, R i → ∀ t ∈ S, chooseRow A f t * x = A i t * b i

def Vote : Prop :=
  ∀ {V : Type} (A : View → V → ℚ) (f : V → V), (∀ i t, polarity (A i t)) →
    (∀ t, polarity (chooseRow A f t)) ∧
    ∀ (b : View → ℚ) (R : View → Prop) (S : Set V), (∀ i, polarity (b i)) → many R →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j) → Disjoint S (disagree A b R) →
    ((∀ i, R i) ∨ ∀ t ∈ S, f t ∈ S) → Match A f b R S

end GroupOptimization.GeneralDeltaIP.ForestLift
