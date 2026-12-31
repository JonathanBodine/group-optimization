import GeneralDeltaChallenges.GridCocut

/-! # Contracting small cocircuits inside a hyperplane -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

def CoStart : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F C D : Set E) (k : ℕ),
    Flat U F → Simplifies U D → Lightest U F C D → Heavy U F k →
    let H := F \ C
    (rk U C ≤ (D ∩ C).ncard ∧
      ∃ J ⊆ H, Layer (center U J) H F ∧ rk (center U J) F = rk U C)

def CoPrune : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F H J D : Set E) (k m w : ℕ),
    2 ≤ k → J ⊆ H → Layer (center U J) H F →
    (∀ B, Cocut U H B → w < 2*k * (D ∩ B).ncard) →
    2*k * (D ∩ (H \ J)).ncard ≤ m * w →
    ∃ A ⊆ H, Layer (center U A) H F ∧ Heavy (center U A) H k ∧
      rk (center U J) H ≤ 2 ^ m * rk (center U A) H

def Tall : Prop :=
  ∀ n k a t : ℕ, 4 ≤ n → 2 ≤ k →
    (∀ {E : Type} [Fintype E] (U : Space E), OmitBoth n U →
      ∀ H, pts U H ≤ a * rk U H) →
    ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
      OmitBoth n U → Flat U F → Heavy U F k → r ≤ rk U F →
      ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
        (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F

end GroupOptimization.GeneralDeltaIP.Grid
