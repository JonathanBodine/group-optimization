import GeneralDeltaChallenges.WingPrune
import GeneralDeltaChallenges.BlockRestoration

/-! # Recovering the center after grouping wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

def Slots (W : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I J : Set ι)
    (F : Finset (Finset C)) : Prop :=
  J ⊆ region p (packed F) ∧ I ∩ region p (packed F) ⊆ J ∧
    ∀ A ∈ F, Private W (region p A) J

def ExtendGroups : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
    Pivots B p I → Pruned B p Y Z F →
      ∃ J, Slots (chop B (region p Y) (region p Z)) p I J F

def WingRestore : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (I J : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
    ThreeConnected B → System B P p I → Pruned B p Y Z F →
    let W := chop B (region p Y) (region p Z)
    Slots W p I J F →
      ∃ (κ : Type) (_ : Fintype κ) (A : Submodule (ZMod 2) (κ → ZMod 2)),
        Expansion A (center W J) ∧ regularDistance A ≤ regularDistance (center B I)

def GroupRestore : Prop :=
  ∀ {ι C κ : Type} [Fintype ι] [Fintype C] [Fintype κ]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I J : Set ι)
    (Y Z : Finset C) (F : Finset (Finset C)) (A : Submodule (ZMod 2) (κ → ZMod 2)),
    Pruned B p Y Z F →
    let W := chop B (region p Y) (region p Z)
    Slots W p I J F → Expansion A (center W J) →
      regularDistance W ≤ 2 * 2 ^ (Flag.nonregularity W + 1) + 4 * regularDistance A

end GroupOptimization.GeneralDeltaIP.Wing
