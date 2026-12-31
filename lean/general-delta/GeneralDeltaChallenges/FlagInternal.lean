import GeneralDeltaChallenges.FlagTangle
import GeneralDeltaChallenges.Test
import GeneralDeltaChallenges.Three

/-! # Reducing a flag bound to internally four-connected minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def InternalTest (a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2)),
    Minor U V → InternalFour V → regularDistance V ≤ a

def ThreeTest (a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2)),
    Minor U V → ThreeConnected V → regularDistance V ≤ a

/-- Assertion 1 of 1c29a409301fa7a7, on actual binary minors. -/
def InternalBound : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ,
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity B ≤ k → InternalTest B a → regularDistance B ≤ b

def RestoreOne : Prop :=
  ∀ k a : ℕ, ∃ L b : ℕ, 1 ≤ L ∧
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
      nonregularity B ≤ k → ThreeTest B a → Tangle B L P →
      (∀ S, cutOrder B S ≤ L → P S → Small B S) → regularDistance B ≤ b

def RestoreTwo : Prop :=
  ∀ k a : ℕ, ∃ L b : ℕ, 2 ≤ L ∧
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
      nonregularity B ≤ k → ThreeConnected B → InternalTest B a → Tangle B L P →
      (∀ S, cutOrder B S ≤ L → P S → Small B S) → regularDistance B ≤ b

def Restoration : Prop := RestoreOne → RestoreTwo → InternalBound

end GroupOptimization.GeneralDeltaIP.Flag
