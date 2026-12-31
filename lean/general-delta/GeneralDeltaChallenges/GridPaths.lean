import GeneralDeltaChallenges.GridLevels

/-! # A shortest path yields the grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {T : Type}

structure PathEdges (F : Set (Set T)) (n : ℕ) (p : Fin (n+1) → T) : Prop where
  inj : Injective p
  mem : ∀ i, p i ∈ ⋃₀ F
  pairs : ∀ i : Fin n, ∃ D ∈ F, ∀ j, p j ∈ D ↔ j = i.castSucc ∨ j = i.succ

def LongPath : Prop :=
  ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
    ∀ {T : Type} [Fintype T] (F : Set (Set T)),
    ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
    ∃ p, PathEdges F n p

def PathGrid : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits E) (p : Fin (n+1) → T),
    Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U

end GroupOptimization.GeneralDeltaIP.Grid
