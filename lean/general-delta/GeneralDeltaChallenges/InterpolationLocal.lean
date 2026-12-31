import GeneralDeltaChallenges.RepairThreePredictions

/-! # Binary edits on selected rows and columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def fits (f : J → Bits I) (D : Set J) (C : Set I) (V : Space I) :=
  ∀ j ∈ D, ∃ x ∈ V, size C (f j - x) ≤ 2

def cost (f : J → Bits I) (D : Set J) (C : Set I) (k : ℕ) :=
  ∃ V : Space I, finrank (ZMod 2) V ≤ k ∧ fits f D C V

def codes (v : Fin k → Bits I) := Submodule.span (ZMod 2) (Set.range v)

def changes (v w : Fin k → Bits I) := {i | ∃ j, v j i ≠ w j i}

def samples (k : ℕ) := 3 * 2^k

def rowTree (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => 1 + (samples k * 2^k) * rowTree k r

def CostFull : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    cost f D Set.univ k ↔ editRows f D k

def CodeRank : Prop :=
  ∀ {I : Type} [Fintype I] (k : ℕ) (v : Fin k → Bits I),
    finrank (ZMod 2) (codes v) ≤ k ∧ Fintype.card (codes v) ≤ 2^k

def FailedRow : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
    (C : Set I) (k : ℕ) (v : Fin k → Bits I), ¬ cost f D C k →
    ∃ j ∈ D, ∃ A ⊆ C, A.ncard ≤ samples k ∧
      ∀ w : Fin k → Bits I, fits f {j} C (codes w) → (A ∩ changes v w).Nonempty

def LocalWitness : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J)
    (C : Set I) (k : ℕ), ¬ cost f D C k → ∀ r (v : Fin k → Bits I),
    ∃ R ⊆ D, R.ncard ≤ rowTree k r ∧
      ∀ w : Fin k → Bits I, (changes v w).ncard ≤ r → ¬ fits f R C (codes w)

def UnionBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (F : I → Set J) (b : ℕ),
    (∀ i ∈ A, (F i).ncard ≤ b) → (⋃ i ∈ A, F i).ncard ≤ A.ncard * b

end GroupOptimization.GeneralDeltaIP.Interpolation
