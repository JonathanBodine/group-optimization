import GeneralDeltaChallenges.GridPadded

/-! # Flats and points in the binary grid class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def hull (U : Space E) (S : Set E) := {i | rk U (insert i S) = rk U S}

def Flat (U : Space E) (F : Set E) := hull U F = F

def Points (U : Space E) (F : Set E) :=
  {P : Set E | Flat U P ∧ rk U P = 1 ∧ P ⊆ hull U F}

def pts (U : Space E) (F : Set E) := (Points U F).ncard

def FlatFacts : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E),
    (∀ S, S ⊆ hull U S ∧ Flat U (hull U S) ∧ rk U (hull U S) = rk U S) ∧
    Monotone (hull U) ∧ (∀ S i, i ∈ hull U S ↔ ∀ x ∈ center U S, x i = 0) ∧
    (∀ D S, hull (center U D) S = hull U (S ∪ D))

def PointCount : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
    rk U F ≤ pts U F ∧ pts U F ≤ 2 ^ rk U F ∧
      {P : Set E | Flat U P ∧ P ⊆ hull U F}.ncard ≤ 2 ^ pts U F

def Density : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ ∀ {E : Type} [Fintype E] (U : Space E),
    OmitBoth n U → ∀ F : Set E, pts U F ≤ a * rk U F

end GroupOptimization.GeneralDeltaIP.Grid
