import GeneralDeltaChallenges.BlockBits
import GeneralDeltaChallenges.Restore

/-! # Reattaching good blocks one at a time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Keep projection onto S in place, padding with zero on its complement. -/
def keep (S : Set ι) := cutSum S (project U S) ⊥

/-- Good order-one blocks can be reattached along a single marker.
Order-zero blocks need only regularity of the projection. -/
def Good (D : Set ι) : Prop :=
  cutOrder U D ≤ 1 ∧ Regular (project U D) ∧ ¬ Bad U D

def GoodExpansion : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I : Set ι) (G : Finset C), Pivots B p I →
    (∀ c ∈ G, Good B (fiber p c)) →
    Expansion (center B I) (keep B (region p G))

def GoodDistance : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I : Set ι) (G : Finset C), Pivots B p I →
    (∀ c ∈ G, Good B (fiber p c)) →
    regularDistance (project B (region p G)) ≤ 4 * regularDistance (center B I)

end GroupOptimization.GeneralDeltaIP.Block
