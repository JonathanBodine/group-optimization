import GeneralDeltaChallenges.GridPairColumns
import GeneralDeltaChallenges.GridTableDensity

/-! # Partitioning each circuit by nonincident columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Express column e as a sum of generators in Y. -/
def Describes [Fintype E] (U : Space E) (Y L : Set E) (M : E → Set E) : Prop :=
  ∀ e ∈ L, e ∉ Y ∧ M e ⊆ Y ∧ Dep U (insert e (M e))

def used (L : Set E × Set E → Set E) (P : Set (Set E)) := ⋃₀ (L '' tests P)

def signsAt (M : E → Set E) (I : Set E) (x : E) := {e ∈ I | x ∈ M e}

def patternsAt (M : E → Set E) (I C : Set E) := signsAt M I '' C

def cellAt (M : E → Set E) (I C s : Set E) := {x ∈ C | signsAt M I x = s}

def varies (M : E → Set E) (C : Set E) (e : E) : Prop :=
  (C ∩ M e).Nonempty ∧ (C \ M e).Nonempty

def Visible (M : E → Set E) (I C : Set E) (e : E) : Prop :=
  ∃ s ∈ patternsAt M I C, varies M (cellAt M I C s) e

def FewCells (M : E → Set E) (L : Set E × Set E → Set E) (P : Set (Set E)) (a : ℕ) : Prop :=
  ∀ C ∈ P, (patternsAt M (used L (P \ {C})) C).ncard ≤ a

def ColumnMasks : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (Y I : Set E),
    Disjoint Y I → I ⊆ hull U Y → ∃ M, Describes U Y I M

def CellDensity : Prop :=
  ∀ n a : ℕ, Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E))
    (I : Set E) (M : E → Set E),
    OmitBoth n U → Direct U P → Describes U (⋃₀ P) I M →
    {C ∈ P | a < (patternsAt M I C).ncard}.ncard ≤ a * I.ncard

def InvisibleCount : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (Y C L I : Set E) (M : E → Set E),
    C ⊆ Y → Describes U Y L M → rk (center U (Y \ C)) L = L.ncard →
    {e ∈ L | ¬ Visible M I C e}.ncard ≤ 2 ^ (patternsAt M I C).ncard

def AvoidChoice : Prop :=
  ∀ {T : Type} [Fintype T] (P : Set T) (B : Set T → Set T) (m d : ℕ),
    (∀ S ⊆ P, S.ncard ≤ m → (B S).ncard ≤ d) →
    m*(m+d) < P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ ∀ C ∈ Q, C ∉ B (Q \ {C})

end GroupOptimization.GeneralDeltaIP.Grid
