import GeneralDeltaChallenges.RepairFinish
import GeneralDeltaChallenges.RelationReduced

/-! # Bounding the rank of a witness by comparison of output spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def closePairs (U : Space M) (k : ℕ) :=
  ∃ W, Generated W ∧ distance U W ≤ k

def pinned (T : Relations.Rel E M) (k : ℕ) :=
  ∀ D, closePairs (attainable T D) k

def repair [Fintype M] (T : Relations.Rel E M) (k : ℕ) :=
  ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ k

def ClosePins : Prop :=
  ∀ {M : Type} [Fintype M] (U : Space M) (k : ℕ), closePairs U k →
    ∀ A : Set M, closePairs (center U A) k

def PinSection : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T V : Relations.Rel E M) (k : ℕ),
    pinned T k → Section T V → closePairs (V.map (marks E M)) k

def ReadWitness : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    Three T (output E M) →
    Three (T.map (marks E M)) Set.univ ∧
    finrank (ZMod 2) (T.map (marks E M)) = finrank (ZMod 2) T

def KernelSum : Prop :=
  ∀ {M : Type} [Fintype M] (W : Space M) (B : Fin 3 → Set M),
    Generated W → Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    W ≤ center W (B 0) ⊔ center W (B 1) ⊔ center W (B 2)

def WitnessBound : Prop :=
  ∀ {M : Type} [Fintype M] (U : Space M) (k : ℕ), Three U Set.univ →
    closePairs U k → finrank (ZMod 2) U ≤ 3*k

def BoundPinned : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    pinned T k → Limit T (output E M) (3*k)

def ZeroLimit : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    Limit T (output E M) 0 ↔ PairGen T

def PinnedRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    EvenMarks T → pinned T k → repair T (repairCost (3*k))

def GeneralRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    pinned T k → repair T (1 + repairCost (3*k))

def Converse : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    repair T k → pinned T k

end GroupOptimization.GeneralDeltaIP.PairRepair
