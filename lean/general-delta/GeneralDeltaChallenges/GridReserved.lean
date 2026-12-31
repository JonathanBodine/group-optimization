import GeneralDeltaChallenges.GridSample

/-! # Many long circuits with bounded orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Reserved [Fintype E] (U : Space E) (P : Set (Set E)) (D : Set E) (m d : ℕ) : Prop
    extends Pieces P where
  off : Disjoint D (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit U C
  big : ∀ C ∈ P, m < C.ncard
  joint : cutOrder (free U D) (⋃₀ P) ≤ d
  localCut : ∀ C ∈ P, cutOrder (free U D) C ≤ 2*d

def ReserveMany : Prop :=
  ∀ d h m l : ℕ, ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (T : Set E),
    Trim U d h → Trim (dual U) d h → FullyLinked U T → b ≤ T.ncard →
    ∃ P : Set (Set E), ∃ D : Set E, P.ncard = l ∧ Reserved U P D m d ∧
      (D ∪ ⋃₀ P).ncard ≤ b

def CountReserved : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (D : Set E) (d h : ℕ),
    Thin U d h → Reserved U P D (h * 2^(2*d+1)) d → P.ncard ≤ d

def ForceBundle : Prop :=
  ∀ n l h : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ h → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (T : Set E),
      OmitBoth n U → FullyLinked U T → b ≤ T.ncard →
      ∃ V : Space E, (V = U ∨ V = dual U) ∧
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle V P ∧ ∀ C ∈ P, h ≤ C.ncard

end GroupOptimization.GeneralDeltaIP.Grid
