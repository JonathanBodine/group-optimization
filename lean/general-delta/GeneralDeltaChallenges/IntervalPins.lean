import GeneralDeltaChallenges.CutPacking

/-!
# Endpoint transversals on a lattice interval

For each endpoint a reference label forces zero value throughout the
interval. A useful pin is comparable to a vertex in a cover on which
effectiveness changes. Implications here may be a preorder.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

namespace CutSystem

variable {V I G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

def Implies (x y : V) : Prop := ∀ X ∈ D.L, x ∈ X → y ∈ X

def Critical (x : V) : Prop :=
  ∃ X ∈ D.L, ∃ Y ∈ D.L, X ⊆ Y ∧ x ∈ Y \ X ∧
    (∀ y ∈ Y \ X, D.Implies x y ∧ D.Implies y x) ∧
    ¬ (D.Effective X ↔ D.Effective Y)

def Safe (X Y E : Finset V) : Prop :=
  ¬ D.Effective E ∧ ∃ a, D.Admits E a ∧
    ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → ∀ b, D.Admits Z b →
     (∑ i, (b i).1) = ∑ i, (a i).1 → (∑ i, (b i).2) = 0

def Useful (X Y : Finset V) (v : V) : Prop :=
  v ∈ Y \ X ∧ ∃ x ∈ Y \ X, D.Critical x ∧ (D.Implies x v ∨ D.Implies v x)

end CutSystem

def IntervalPins : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (D : CutSystem I V G) (X Y : Finset V), X ∈ D.L → Y ∈ D.L → X ⊆ Y →
      D.Safe X Y X → D.Safe X Y Y →
      ∃ P : Finset V, P.card ≤ k ∧ (∀ v ∈ P, D.Useful X Y v) ∧
        ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → Changes P Z

end GroupOptimization.GeneralDeltaIP.Packing
