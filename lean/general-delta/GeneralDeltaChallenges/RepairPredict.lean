import GeneralDeltaChallenges.RepairBlocks

/-! # Two disjoint column bases and a common prediction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def rows (f : J → Bits I) (R : Set J) := Submodule.span (ZMod 2) (f '' R)

def Square (f : J → Bits I) (R : Set J) (A : Set I) :=
  chart (rows f R) A ∧ finrank (ZMod 2) (rows f R) = R.ncard

structure Twin (f : J → Bits I) (T : Set J) (C : Set I) (R : Set J) (A B : Set I) : Prop where
  sub : R ⊆ T
  left : A ⊆ C
  right : B ⊆ C
  apart : Disjoint A B
  first : Square f R A
  second : Square f R B

def predicts (C D : Set I) (x y : Bits I) :=
  (∀ i ∈ D, x i = y i) ∧ size C (x-y) ≤ 1

def TwinExtend : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A : Set I),
    Square f R A → ∀ j ∉ R, ∀ y ∈ rows f R, (∀ a ∈ A, f j a = y a) →
    ∀ i, f j i ≠ y i → Square f (insert j R) (insert i A)

def TwoPredictions : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I),
    ∃ R A B, Twin f T C R A B ∧ ∀ j ∈ T \ R,
      ∃ y ∈ rows f R, predicts (C \ (A ∪ B)) A (f j) y ∨ predicts (C \ (A ∪ B)) B (f j) y

def CommonPrediction : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I) (n b : ℕ),
    (∀ R A B, Twin f T C R A B → R.ncard ≤ n) →
    n + 2^(2*n+1)*b < T.ncard →
    ∃ R A B, Twin f T C R A B ∧ ∃ S ⊆ T \ R, b < S.ncard ∧ ∃ y ∈ rows f R,
      (∀ i ∈ S, size (C \ (A ∪ B)) (f i - y) ≤ 1) ∧
      (∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ A ∪ B, f i e = f j e) ∧
      (∀ i ∈ S, (∀ e ∈ A ∪ B, f i e = 0) → y = 0)

def manyEqual (f : J → Bits I) (T : Set J) (A : Set I) :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ e ∈ A, f i e = f j e

def EqualClass : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (A : Set I) (b : ℕ),
    2^A.ncard * b < T.ncard → ∃ S ⊆ T, b < S.ncard ∧ manyEqual f S A

end GroupOptimization.GeneralDeltaIP.PairRepair
