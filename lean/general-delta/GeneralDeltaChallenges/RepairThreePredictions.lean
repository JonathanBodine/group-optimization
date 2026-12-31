import GeneralDeltaChallenges.RepairTable

/-! # Three predictions and the cost of editing a table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def Triple (f : J → Bits I) (R : Set J) (O : Set I) :=
  Three (rows f R) O ∧ finrank (ZMod 2) (rows f R) = R.ncard

def ThreePredictions : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (O : Set I),
    ∃ R ⊆ D, Triple f R O ∧ ∃ A ⊆ O, A.ncard ≤ 3*R.ncard ∧
      ∀ j ∈ D, ∃ y ∈ rows f R, size (O \ A) (f j - y) ≤ 2

def editRows (f : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ F : Space I, finrank (ZMod 2) F ≤ k ∧
    ∀ j ∈ D, ∃ e ∈ F, wt (f j - e) ≤ 2

def FourCost : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    (∀ R ⊆ D, Triple f R Set.univ → R.ncard ≤ k) → editRows f D (4*k)

def TableConverse : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
    Limit T (output E M) n → tableCost T (4*n)

def RepairedTables : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    repair T k → tableCost T (12*k)

end GroupOptimization.GeneralDeltaIP.PairRepair
