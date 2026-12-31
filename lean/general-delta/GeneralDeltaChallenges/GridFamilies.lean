import GeneralDeltaChallenges.GridLayers

/-! # Counting good flats and losses under contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Level (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  ∀ P ∈ F, Flat U P ∧ rk U P = j

def Quality (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  Level U j F ∧ ∀ P ∈ F, Good U P

def above (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  {Q | Flat U Q ∧ rk U Q = j+1 ∧ ∃ P ∈ F, ∃ R ∈ F, P ≠ R ∧ P ⊆ Q ∧ R ⊆ Q ∧ ¬ Q ⊆ P ∪ R}

def reduceAt (U : Space E) (F : Set (Set E)) (e : E) :=
  hull (center U {e}) '' {P ∈ F | e ∉ P}

def overFlat (U : Space E) (F : Set (Set E)) (e : E) (Q : Set E) :=
  {P ∈ F | e ∉ P ∧ hull (center U {e}) P = Q}

def totalLoss [Fintype E] (U : Space E) (F : Set (Set E)) (D : Set E) :=
  ∑ e ∈ D.toFinset, (F.ncard - (reduceAt U F e).ncard)

def flatCost (j : ℕ) := 2 ^ j * 2 ^ (2 ^ j)

def UpperQuality : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)),
    Quality U j F → Quality U (j+1) (above U j F) ∧
      ∀ e, Quality (center U {e}) j (reduceAt U F e) ∧
        reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e)

def Collide : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D → ∀ Q,
      Q ∈ above U j F ↔ ∃ e ∈ D, 2 ≤ (overFlat U F e Q).ncard

def LossFormula : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (e : E),
    Level U j F → e ∉ hull U ∅ →
    F.ncard = (reduceAt U F e).ncard + {P ∈ F | e ∈ P}.ncard +
      ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1)

def LossBounds : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D →
      (above U j F).ncard ≤ totalLoss U F D ∧
      totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard

def GrowthBound : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (F : Set (Set E)),
      OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

end GroupOptimization.GeneralDeltaIP.Grid
