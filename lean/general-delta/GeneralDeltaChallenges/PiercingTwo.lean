import GeneralDeltaChallenges.PiercingPrices

/-! # Hitting intervals on two finite orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

def pair [LinearOrder P] [LinearOrder Q] (a b : I → P) (c d : I → Q) (i : I) : Set (P ⊕ Q) :=
  Sum.inl '' Set.Icc (a i) (b i) ∪ Sum.inr '' Set.Icc (c i) (d i)

def FirstPoints : Prop :=
  ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (a b : I → P) (c d : I → Q),
    MeetsAt (pair a b c d) (fun i ↦ {Sum.inl (a i),Sum.inr (c i)})

def Earliest : Prop :=
  ∀ {I P : Type} [LinearOrder P] (a b : I → P) (D : Finset I), (∀ i ∈ D, a i ≤ b i) →
    ∃ R ⊆ D, (R : Set I).Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
      ∀ i ∈ D, ∃ j ∈ R, b j ∈ Set.Icc (a i) (b i)

def Heavy : Prop :=
  ∀ {I P : Type} [LinearOrder P] [Fintype I] [Fintype P]
    (a b : I → P) (c : P → ℚ), (∀ i, a i ≤ b i) → (∀ p, 0 ≤ c p) →
    ∃ R : Set P, (R.ncard : ℚ) ≤ 2 * ∑ p, c p ∧
      ∀ i, 1 ≤ 2 * mass c (Set.Icc (a i) (b i)) → (R ∩ Set.Icc (a i) (b i)).Nonempty

def TwoOrders : Prop :=
  ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] [Fintype I] [Fintype P] [Fintype Q]
    (a b : I → P) (c d : I → Q) (k : ℕ),
    (∀ i, a i ≤ b i) → (∀ i, c i ≤ d i) → budget (pair a b c d) univ k →
    ∃ (A : Set P) (B : Set Q), A.ncard + B.ncard ≤ 8*k ∧
      ∀ i, (A ∩ Set.Icc (a i) (b i)).Nonempty ∨ (B ∩ Set.Icc (c i) (d i)).Nonempty

end GroupOptimization.GeneralDeltaIP.Piercing
