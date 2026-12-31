import GeneralDeltaChallenges.BlockLift

/-! # A partition with center controlled by the three-connected minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

/-- Empty fibers do not contribute private rank. All other blocks are
represented by a tag in the original ground set. -/
def OrderOne : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
    Flag.Tangle U 1 P →
    ∃ (p : ι → ι) (I : Set ι), Partition U P 1 p ∧ Pivots U p I ∧
      ∀ R, Simplifies (center U I) R → 4 ≤ Nat.card R →
        ThreeConnected (project (center U I) R)

def CenterOne : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
    (a : ℕ), Flag.Tangle U 1 P → Flag.ThreeTest U a →
    ∃ (p : ι → ι) (I : Set ι), Partition U P 1 p ∧ Pivots U p I ∧
      regularDistance (center U I) ≤ max 1 a

/-- A local bound with the partition as input, from 98c6ed174daf279d. -/
def RestoreBlocks : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ,
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι),
      Flag.nonregularity U ≤ k → Partition U (Flag.Small U) 1 p →
      Pivots U p I → regularDistance (center U I) ≤ a → regularDistance U ≤ b

def OrderOneReduction : Prop := RestoreBlocks → Flag.RestoreOne

end GroupOptimization.GeneralDeltaIP.Block
