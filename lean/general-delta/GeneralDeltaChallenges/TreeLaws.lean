import GeneralDeltaChallenges.PassParts
import GeneralDeltaChallenges.ReadFrame
import GeneralDeltaChallenges.ParallelJoin

/-! # A modular splitting criterion for bounded trees of factors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

open DisplayTree Terminals Binary

def tree (P : Gain.Family) : ℕ → Gain.Family
  | 0 => P
  | h+1 => either P (Flow.Parallel (tree P h) (tree P h))

def TreeLaws : Prop := ∀ P, Admits P → ∀ h, Admits (tree P h)

def TreeReads : Prop :=
  ∀ E P, Gain.Represents E P → (∀ X, P 0 X) →
    ∀ h, Gain.Represents (products E h) (tree P h)

def DualCase : Prop :=
  ∀ q, ∃ P : Gain.Family, Admits P ∧
    ∀ {n : ℕ} (F : Terminals.Frame n), F.Valid q → P n (dual F.space)

def BothCases : Prop := DualCase → ∀ q h, divisible (products (reported q) h)

def PriceReduction : Prop :=
  DualCase → (∀ q, priced (reported q)) →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terrain
