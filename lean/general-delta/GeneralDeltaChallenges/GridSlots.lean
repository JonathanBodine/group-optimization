import GeneralDeltaChallenges.GridRows

/-! # Intervals of strands with a common set of row types -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def region (f : E → ℕ) (a b : ℕ) := {e | a ≤ f e ∧ f e < b}

def Slots (P : Set (Set E)) (f : E → ℕ) (g : ℕ → ℕ) (l : ℕ) :=
  StrictMono g ∧ ∀ i < l, ∃ C ∈ P, C ⊆ region f (g i) (g (i+1))

def palette {t : ℕ} (R : Set E) (f : E → ℕ) (z : E → RowType t) (a b : ℕ) :=
  z '' (R ∩ region f a b)

def BroadSlots : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} [Fintype E] (P : Set (Set E)) (f : E → ℕ),
    Pieces P → Set.InjOn f (⋃₀ P) →
    (∀ i, (straddling P {e | f e < i}).ncard ≤ t+1) →
    k ≤ P.ncard → ∃ g, Slots P f g l

def SamePalette : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} (P : Set (Set E)) (R : Set E)
    (f : E → ℕ) (z : E → RowType t) (g : ℕ → ℕ),
    Slots P f g k → ∃ g' Z, Slots P f g' l ∧
      ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z

end GroupOptimization.GeneralDeltaIP.Grid
