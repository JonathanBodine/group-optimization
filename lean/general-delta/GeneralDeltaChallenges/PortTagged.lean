import GeneralDeltaChallenges.PortMake

/-! # The two-dimensional quotient of a marked wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open BinaryCode Replication

def TaggedRank : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Space E), tagged U V →
    U ≤ V ∧ finrank Bin V ≤ finrank Bin U + 2

def TaggedCopies : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U V : Space E) (d : F → E), tagged U V →
    tagged (copies U d) (copies V d)

def Canonical : Prop :=
  ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), tagged (space A) (space B) →
    (makeTable A B).valid ∧ (makeTable A B).spans (space A) (space B) ∧
    supported (makeTable A B)

def BlockExists : Prop :=
  ∀ {E : Type} [Fintype E] {Q P : Submodule ℚ (E → ℚ)},
    cleanPair Q P → tagged (modTwo Q) (modTwo P) →
    ∃ (r : ℕ) (B : Board E r), B.Valid ∧ spanRows ℚ B.T = Q ∧
      spanRows ℚ (twin B.T B.a B.b) = P

end GroupOptimization.GeneralDeltaIP.PortChart
