import GeneralDeltaChallenges.Width

/-! # Terminal sets and branch-width in a represented space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K E : Type} [Field K]

def FullyLinked (U : Submodule K (E → K)) (T : Set E) : Prop :=
  ∀ S : Set E, min (Nat.card ↥(T ∩ S)) (Nat.card ↥(T \ S)) ≤ cutOrder U S

def ManyTerminals : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (m : ℕ),
    4 ≤ m → m < branchWidth U → ∃ T : Set E, Nat.card T = m ∧ FullyLinked U T

def LinkedLower : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E),
    2 ≤ Nat.card T → FullyLinked U T → Nat.card T ≤ 3 * branchWidth U

structure Critical [Fintype E] (U : Submodule K (E → K)) (T : Set E) : Prop where
  linked : FullyLinked U T
  least : ∀ {F : Type} [Fintype F] (V : Submodule K (F → K)) (R : Set F),
    Minor U V → Nat.card R = Nat.card T → FullyLinked V R → Nat.card E ≤ Nat.card F

def SmallestLinked : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E),
    FullyLinked U T → ∃ (F : Type) (_ : Fintype F) (V : Submodule K (F → K)) (R : Set F),
      Minor U V ∧ Nat.card R = Nat.card T ∧ Critical V R

def Deficit : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E) (s : ℕ),
    Nat.card T = 2*s → ¬ FullyLinked U T →
    ∃ S : Set E, Nat.card ↥(T ∩ S) = s ∧ Nat.card ↥(T \ S) = s ∧ cutOrder U S < s

end GroupOptimization.GeneralDeltaIP.Grid
