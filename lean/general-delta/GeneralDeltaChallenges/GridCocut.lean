import GeneralDeltaChallenges.GridLayers

/-! # Small cocircuits in a flat -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- A cocircuit of the restriction to a flat, specified by its complementary hyperplane. -/
structure Cocut (U : Space E) (F C : Set E) : Prop where
  sub : C ⊆ F
  flat : Flat U (F \ C)
  rank : rk U (F \ C) + 1 = rk U F

def activeOn (F : Set E) (x : Bits E) := {i ∈ F | x i ≠ 0}

def Heavy (U : Space E) (F : Set E) (k : ℕ) : Prop :=
  ∀ C, Cocut U F C → rk U F < k * rk U C

def Lightest (U : Space E) (F C D : Set E) : Prop :=
  Cocut U F C ∧ ∀ B, Cocut U F B → (D ∩ C).ncard ≤ (D ∩ B).ncard

def CoSupport : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E), Flat U F →
    (0 < rk U F → ∃ C, Cocut U F C) ∧
    (∀ C, Cocut U F C → ∃ x ∈ U, activeOn F x = C) ∧
    (∀ x ∈ U, (activeOn F x).Nonempty → ∃ C ⊆ activeOn F x, Cocut U F C)

def CoHalf : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F C D : Set E), Flat U F →
    Lightest U F C D → ∀ B, Cocut U (F \ C) B → (D ∩ C).ncard ≤ 2 * (D ∩ B).ncard

def CoLayer : Prop :=
  ∀ (n a k : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
      OmitBoth n U → Flat U F → pts U F ≤ a * rk U F →
      0 < rk U F → Heavy U F k →
      ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
        rk U F ≤ k * (1 + 2 ^ (2*a*k) * rk (center U J) H)

def SmallCocircuit : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
      OmitBoth n U → Flat U F → r ≤ rk U F →
      ∃ C, Cocut U F C ∧ k * rk U C ≤ rk U F

end GroupOptimization.GeneralDeltaIP.Grid
