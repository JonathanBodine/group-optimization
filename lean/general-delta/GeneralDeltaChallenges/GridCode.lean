import GeneralDeltaChallenges.GridGates
import GeneralDeltaChallenges.GridTableDensity

/-! # The binary equations on a complete bipartite graph of retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Board (k : ℕ) := Fin k × Fin k

def Fits (common : Bool) (a b : Bits (Board k)) : Prop :=
  (∀ i, Mode common (fun j ↦ a (i,j))) ∧ (∀ j, Mode common (fun i ↦ b (i,j)))

/-- Two labels per edge, each joining its own endpoint to a free bit.
All assignments satisfying the local parity or equality conditions lift. -/
def HasCode (U : Space E) (k : ℕ) (common : Bool) : Prop :=
  ∃ r p q : Board k → E,
    (∀ x ∈ U, ∃ a b, Fits common a b ∧ ∀ z,
      x (p z) = a z + x (r z) ∧ x (q z) = b z + x (r z)) ∧
    (∀ a b u : Bits (Board k), Fits common a b → ∃ x ∈ U, ∀ z,
      x (r z) = u z ∧ x (p z) = a z + u z ∧ x (q z) = b z + u z)

def ForceCode : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space E) (common : Bool), OmitBoth n V ∧ HasCode V k common

def CodeDensity : Prop :=
  ∀ n a k : ℕ, Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (common : Bool),
    OmitBoth n U → HasCode U k common → k * k ≤ a * (2*k)

end GroupOptimization.GeneralDeltaIP.Grid
