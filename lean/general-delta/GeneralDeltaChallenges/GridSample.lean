import GeneralDeltaChallenges.GridLong
import GeneralDeltaChallenges.GridSeries

/-! # Short sampled links and low cuts by deleting few labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def ShortLink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (p d h : ℕ),
    Trim U d h → S.ncard = p → Disjoint S T → Connects U S T p →
    ∃ J : Set E, J.ncard ≤ h * 2^p ∧
      ∀ D, Disjoint (S ∪ T ∪ J) D → Connects (free U D) S T (p-d)

def SmallSample : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (T W : Set E) (p d h : ℕ),
    Trim U d h → FullyLinked U T → W ⊆ T → W.ncard = 3*p →
    ∃ X : Set E, X.ncard ≤ 3*p + 2^(6*p) * (h * 2^p) ∧ W ⊆ X ∧
      Balanced (free U Xᶜ) W p (p-d)

def FreshCircuit : Prop :=
  ∀ d h a m : ℕ, ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (T H : Set E),
      Trim U d h → FullyLinked U T → b ≤ T.ncard → H.ncard ≤ a →
      ∃ C : Set E, Circuit U C ∧ Disjoint H C ∧ m < C.ncard ∧ C.ncard ≤ b

def Seal : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D Y : Set E) (d h : ℕ),
    Trim (dual U) d h → Disjoint D Y →
    ∃ B : Set E, Disjoint (D ∪ Y) B ∧ B.ncard ≤ h * 2 ^ Y.ncard ∧
      cutOrder (free U (D ∪ B)) Y ≤ d

end GroupOptimization.GeneralDeltaIP.Grid
