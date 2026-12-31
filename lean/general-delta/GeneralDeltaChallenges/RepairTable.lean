import GeneralDeltaChallenges.RepairPinned

/-! # Repairs inferred from the output tables of a display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def physical (E M : Type) : Set (E ⊕ M) := Set.range Sum.inl

def tableCost (T : Relations.Rel E M) (k : ℕ) :=
  ∀ B ⊆ physical E M, chart T B →
    ∃ F : Space M, finrank (ZMod 2) F ≤ k ∧
      ∀ i ∈ B, ∀ x, release T B i x → ∃ e ∈ F, wt (marks E M x - e) ≤ 2

def TableSection : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (D : Set E),
    Faithful T → let W := center T (Sum.inl '' D)
    ∃ A B, A ⊆ B ∧ B ⊆ physical E M ∧ chart W A ∧ chart T B ∧
      ∀ i ∈ A, ∀ x, release W A i x → release T B i x

def SpanDistance : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (A : Set J) (F : Space I),
    (∀ i ∈ A, f i - g i ∈ F) → distance (rows f A) (rows g A) ≤ finrank (ZMod 2) F

def ChartCompare : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (B : Set (E ⊕ M))
    (F : Space M), chart T B →
    (∀ i ∈ B, ∀ x, release T B i x → ∃ e ∈ F, wt (marks E M x - e) ≤ 2) →
    closePairs (T.map (marks E M)) (finrank (ZMod 2) F)

def TablePinned : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    Faithful T → tableCost T k → pinned T k

def TableBound : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    Faithful T → tableCost T k → Limit T (output E M) (3*k)

def TableRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
    Faithful T → EvenMarks T → tableCost T k → repair T (repairCost (3*k))

end GroupOptimization.GeneralDeltaIP.PairRepair
