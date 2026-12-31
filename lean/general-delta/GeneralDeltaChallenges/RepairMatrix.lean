import GeneralDeltaChallenges.RepairThreePredictions

/-! # Matrix rank formulation of the display estimate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def matrixCost [Fintype I] (A : Matrix J I (ZMod 2)) (k : ℕ) :=
  ∃ B : Matrix J I (ZMod 2), (A - B).rank ≤ k ∧ ∀ i, wt (B i) ≤ 2

def MatrixEdit : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    editRows f D k ↔ matrixCost (Matrix.of (fun i : D ↦ f i.val)) k

def OutputTable (T : Relations.Rel E M) (B : Set (E ⊕ M)) (A : Matrix B M (ZMod 2)) :=
  B ⊆ physical E M ∧ chart T B ∧
    ∀ i : B, ∀ x, release T B i.val x → A i = marks E M x

def MatrixTables : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    tableCost T k ↔ ∀ B A, OutputTable T B A → matrixCost A k

def FourTimes : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
    Limit T (output E M) n →
    ∀ B A, OutputTable T B A →
    ∃ A' : Matrix B M (ZMod 2), (A - A').rank ≤ 4*n ∧ ∀ i, (support (A' i)).ncard ≤ 2

end GroupOptimization.GeneralDeltaIP.PairRepair
