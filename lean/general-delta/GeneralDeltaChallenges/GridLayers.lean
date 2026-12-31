import GeneralDeltaChallenges.GridFlats

/-! # Spanning layers of flats in the binary grid class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Layer (U : Space E) (P Q : Set E) : Prop where
  low : Flat U P
  high : Flat U Q
  sub : P ⊆ Q
  rise : rk U Q = rk U P + 1
  span : rk U (Q \ P) = rk U Q

structure Ladder (U : Space E) (F : ℕ → Set E) (t : ℕ) : Prop where
  start : Flat U (F 0)
  step : ∀ i < t, Layer U (F i) (F (i+1))

def Good (U : Space E) (P : Set E) :=
  ∃ (F : ℕ → Set E) (t : ℕ), Ladder U F t ∧ rk U (F 0) = 1 ∧ F t = P

def GridBasis : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (J : Set E),
    rk U J = J.ncard → (n+1)^2 ≤ J.ncard →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ e : E, ∀ x ∈ U, x e = x i + x j) →
      HasMinor U (gradient n)

def LayerGrowth : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P Q : Set E),
    OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
    ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q

def LayerBound : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (F : ℕ → Set E) (t : ℕ),
    OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ 2 ^ ((n+1)^2)

def GoodLimit : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P : Set E),
    OmitBoth n U → Good U P → rk U P ≤ (n+1)^2 + 2 ^ ((n+1)^2)

def GoodCover : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P A B : Set E),
    Good U P → Flat U A → Flat U B → P ⊆ A ∪ B → P ⊆ A ∨ P ⊆ B

def GoodProjection : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (e : E),
    Good U P → e ∉ P → Good (center U {e}) (hull (center U {e}) P)

end GroupOptimization.GeneralDeltaIP.Grid
