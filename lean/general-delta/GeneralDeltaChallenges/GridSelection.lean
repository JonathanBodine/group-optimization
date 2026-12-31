import GeneralDeltaChallenges.GridShorten

/-! # Two selections from a common bundle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Independent circuit spans. -/
structure Direct (U : Space E) (P : Set (Set E)) : Prop extends Pieces P where
  circuit : ∀ C ∈ P, Circuit U C
  skew : Skew U P

def PairLinks (U : Space E) (P : Set (Set E)) (h : ℕ) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D →
    Connects (center U (⋃₀ (P \ {C,D}))) C D h

def CommonLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects U C A A.ncard

def SerialLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∃ f : Set E → ℕ, Set.InjOn f P ∧
    ∀ C ∈ P, Connects (center U (⋃₀ {D ∈ P | f D < f C})) C A A.ncard

def AllLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects (center U (⋃₀ (P \ {C}))) C A A.ncard

def OneReserve : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (R : Set E),
    Bundle U P → R ∈ P → Direct (center U R) (P \ {R})

def PinDirect : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)), Direct U P →
    Bundle U P ∧ ∀ Q ⊆ P, Direct (center U (⋃₀ Q)) (P \ Q)

def BeginSelection : Prop :=
  ∀ (g : ℕ → ℕ) (a d : ℕ), Monotone g → 1 ≤ a → 1 ≤ d →
    ∃ l h : ℕ, 1 ≤ l ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      Minimum.Controlled U g → Bundle U P → P.ncard = l → (∀ C ∈ P, h ≤ C.ncard) →
      ∃ Q ⊆ P, ∃ A : Set E, Q.ncard = d ∧ A.ncard = a ∧ CommonLinks U Q A

def WholeStrands : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ d : ℕ, 3 ≤ d → ∃ r : ℕ, d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint X Y → Connects U X Y t →
      Bundle U P → Disjoint (X ∪ Y) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

def NoCircuitFamily : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h → False

end GroupOptimization.GeneralDeltaIP.Grid
