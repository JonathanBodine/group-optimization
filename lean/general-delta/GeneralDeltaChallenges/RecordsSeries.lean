import GeneralDeltaChallenges.RecordsPick

/-! # Sequencing independent pairs of gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure Entry (I J : Type) where
  row : J
  pair : Pairs I

def lower (f : J → Bits I) (N : I → Set I) (a b : Entry I J) :=
  (∀ i x j y, b.pair j y ∉ N (a.pair i x)) ∧ a.row ≠ b.row ∧
    ∀ j, f a.row (b.pair j false) = f a.row (b.pair j true)

def fresh (f : J → Bits I) (B : Set I) (A : Set J) (v : Entry I J) :=
  v.row ∉ A ∧ Injective (uncurry v.pair) ∧ ∀ i, v.pair i false ∉ B ∧ v.pair i true ∉ B ∧
    f v.row (v.pair i false) ≠ f v.row (v.pair i true)

def series (f : J → Bits I) (N : I → Set I) (B : Set I) (A : Set J) (u : Fin n → Entry I J) :=
  (∀ i, fresh f B A (u i)) ∧ ∀ i j, i < j → lower f N (u i) (u j)

def Next : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
    (B : Set I) (A : Set J), A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
    ∃ v, fresh f B A v ∧ ∀ j ∈ A, ∀ b, f j (v.pair b false) = f j (v.pair b true)

def Series : Prop :=
  ∀ n h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
    (N : I → Set I) (B : Set I) (A : Set J),
    (∀ i, (N i).ncard ≤ h) → A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
    ∃ u : Fin n → Entry I J, series f N B A u

end GroupOptimization.GeneralDeltaIP.Records
