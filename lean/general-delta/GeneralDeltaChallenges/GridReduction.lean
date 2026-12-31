import GeneralDeltaChallenges.GridExchange
import GeneralDeltaChallenges.GridCross

/-! # A binary grid theorem from controlled linked sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def OmitBoth {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)) : Prop :=
  ¬ HasMinor U (gradient n) ∧ ¬ HasMinor (dual U) (gradient n)

def DualGrid : Prop :=
  ∀ n : ℕ, HasMinor (dual (gradient (n+1))) (gradient n)

def BothPolarities : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)),
    ¬ HasMinor U (gradient n) → OmitBoth (n+1) U

def LinkedBound : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℕ), 4 ≤ n → Monotone g → (∀ t, 0 < g t) → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) (T : Set E),
      OmitBoth n U → Minimum.Controlled U g → FullyLinked U T → Nat.card T ≤ b

def BinaryGrid : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ w : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)),
      ¬ HasMinor U (gradient n) → branchWidth U ≤ w

def LinkedReduction : Prop := LinkedBound → BinaryGrid

def RationalReduction : Prop := LinkedBound → ExcludedBound

end GroupOptimization.GeneralDeltaIP.Grid
