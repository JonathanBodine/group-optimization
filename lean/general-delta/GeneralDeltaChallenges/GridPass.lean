import GeneralDeltaChallenges.GridSelection

/-! # Selecting a circuit family by two passes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

def SelectionStep : Prop :=
  ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
    ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
      Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
        Connects (center U (⋃₀ Q)) C B B.ncard

def FirstPass : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Bundle U P → r ≤ P.ncard → CommonLinks U P A →
      ∃ R ∈ P, ∃ Q ⊆ P \ {R}, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧
        Direct (center U R) Q ∧ SerialLinks (center U R) Q B

def SecondPass : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Direct U P → r ≤ P.ncard → SerialLinks U P A →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧ Direct U Q ∧ AllLinks U Q B

def PairSelection : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (h : ℕ),
    Direct U P → AllLinks U P A → 2*h ≤ A.ncard → PairLinks U P h

def PassReduction : Prop := WholeStrands → FirstPass ∧ SecondPass

def CircuitReduction : Prop := WholeStrands → NoCircuitFamily → LinkedBound

end GroupOptimization.GeneralDeltaIP.Grid
