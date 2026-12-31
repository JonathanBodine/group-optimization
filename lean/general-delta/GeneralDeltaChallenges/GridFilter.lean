import GeneralDeltaChallenges.GridSelection
import GeneralDeltaChallenges.GridReserve

/-! # Protecting a pair while retaining nullity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Earlier pins are kept on the ground set as zeros. -/
def PairTest (U : Space E) (Y C D : Set E) (k : ℕ) : Prop :=
  Connects (center U (Y \ (C ∪ D))) C D k

def TestShrink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (C D : Set E) (t : ℕ),
    Disjoint C D → nullity U (C ∪ D) ≤ 2 → Connects U C D (t+2) →
      ∃ X ⊆ C, ∃ Y ⊆ D, ∃ I ⊆ C ∪ D,
        X.ncard = t ∧ Y.ncard = t ∧ Connects (center U I) X Y t ∧
        center (center U I) (X ∪ Y) = center U (C ∪ D)

def PreserveOne : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (C D Z : Set E),
      OmitBoth n U → Disjoint C D → Disjoint (C ∪ D) Z →
      nullity U (C ∪ D) ≤ 2 → Connects U C D t →
      h ≤ nullity (center U (C ∪ D)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (C ∪ D)) S ∧ Connects (center U S) C D b

/-- A set of ordered pairs. This avoids choosing representatives of
unordered pairs. -/
def tests (P : Set (Set E)) := {p : Set E × Set E | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2}

def TestPair : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E),
    Direct U P → (C,D) ∈ tests P →
    let A := (⋃₀ P) \ (C ∪ D)
    (A = ⋃₀ (P \ {C,D})) ∧ nullity (center U A) (C ∪ D) = 2 ∧
      overlap (center U A) C D = 0

def PreserveMany : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
      h ≤ nullity (center U (⋃₀ P)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
        ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b

end GroupOptimization.GeneralDeltaIP.Grid
