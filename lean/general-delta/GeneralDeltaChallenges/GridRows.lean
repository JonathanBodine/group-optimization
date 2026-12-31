import GeneralDeltaChallenges.GridBasisOrder

/-! # Row types and labels in the ordered common basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Axes (U : Space E) (B : Set E) (w : E → Bits E) : Prop :=
  ∀ r ∈ B, w r ∈ U ∧ ∀ i ∈ B, w r i = if i = r then 1 else 0

abbrev RowType (t : ℕ) := Fin (2^t)

structure RowTable [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t)) : Prop
    extends BasisOrder U X Y P t f where
  axes : Axes U (X ∪ ordinary X Y P) w
  tag : ∀ r ∈ ordinary X Y P, ∀ s ∈ ordinary X Y P,
    z r = z s ↔ ∀ i ∈ Y, w r i = w s i
  bit : ∀ r ∈ ordinary X Y P, ∀ e ∈ ⋃₀ P,
    w r e = if f r < f e ∧ z r ∈ H e then 1 else 0

def ReadRows : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f →
    ∃ w z H, RowTable U X Y P t f w z H

def ReadBasis : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E), IsBasis U B →
    (∃ w, Axes U B w) ∧ (∀ w, Axes U B w →
      ∀ x ∈ U, x = ∑ r ∈ B.toFinset, x r • w r)

end GroupOptimization.GeneralDeltaIP.Grid
