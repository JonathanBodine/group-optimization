import GeneralDeltaChallenges.TableCut

/-! # Splitting a family of minimum cuts into independent blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def optimum (U : Space E) (A B : Set E) (m : ℕ) :=
  {D : Set E | A ⊆ D ∧ Disjoint D B ∧ cutOrder U D = m}

def Bands (U : Space E) (A B : Set E) (m : ℕ) (s : I → Set E) :=
  Grid.Connects U A B m ∧
    (∃ D ∈ optimum U A B m, ∀ i, Disjoint D (s i)) ∧
    ∀ i, ∃ D ∈ optimum U A B m, s i ⊆ D ∧ ∀ j, i ≠ j → Disjoint D (s j)

structure Pieces (U : Space E) (m : ℕ) (s : I → Set E) (A D : Set E)
    (R : I → Set E) : Prop where
  base : A ⊆ D
  order : cutOrder U A = m
  top : cutOrder U D = m
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  covers : ∀ i, s i ⊆ R i
  all : (⋃ i, R i) = D \ A
  tight : ∀ i, cutOrder U (A ∪ R i) = m ∧ cutOrder U (D \ R i) = m

def DisjointBands : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (A B : Set E)
    (m : ℕ) (s : I → Set E), Bands U A B m s →
      ∃ L D R, Pieces U m s L D R ∧ A ⊆ L ∧ Disjoint D B

def separate (U : Space E) (D : Set E) :=
  cutSum D (project U D) (project U Dᶜ)

def isolate (U : Space E) (A : Set E) :=
  cutSum A (project U A) (sectionSpace U Aᶜ)

def middle (U : Space E) (A D : Set E) := isolate (separate U D) A

def MiddleDistance : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A D : Set E), A ⊆ D →
    distance U (middle U A D) ≤ cutOrder U A + cutOrder U D

def MiddleWords : Prop :=
  ∀ {E : Type} (U : Space E) (A D : Set E), A ⊆ D → ∀ x,
    x ∈ middle U A D ↔ (∃ a ∈ U, Set.EqOn x a A) ∧
      (∃ b ∈ U, Set.EqOn x b Dᶜ) ∧ (∃ c ∈ center U A, Set.EqOn x c (D \ A))

def Intervals : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A D R : Set E) (m : ℕ),
    A ⊆ D → R ⊆ D \ A → cutOrder U A = m → cutOrder U D = m →
    cutOrder U (A ∪ R) = m → cutOrder U (D \ R) = m →
      rk (center U A) R + rk (center U A) ((D \ A) \ R) = rk (center U A) (D \ A)

def MiddleClosed : Prop :=
  ∀ {E I : Type} [Fintype E] (U : Space E) (m : ℕ) (s : I → Set E) (A D : Set E)
    (R : I → Set E), Pieces U m s A D R →
      ∀ i, ∀ x ∈ middle U A D, (R i).indicator x ∈ middle U A D

end GroupOptimization.GeneralDeltaIP.TableCut
