import GeneralDeltaChallenges.GridSlots

/-! # A selected family with a preceding gap for every strand -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {t : ℕ}

/-- W are the rows in the chosen interval. The extra strand before W
witnesses zero sums on these rows. -/
structure Window (P Q : Set (Set E)) (R W : Set E) (f : E → ℕ)
    (z : E → RowType t) (Z : Set (RowType t)) (σ : Set E → ℕ) : Prop where
  sub : Q ⊆ P
  rows : W ⊆ R
  types : z '' W = Z
  early : ∃ C ∈ P, ∀ r ∈ W, ∀ e ∈ C, f e < f r
  before : ∀ r ∈ R, r ∉ W →
    (∀ e ∈ ⋃₀ Q, f r < f e) ∨ (∀ e ∈ ⋃₀ Q, f e < f r)
  inj : Set.InjOn σ Q
  order : ∀ C ∈ Q, ∀ D ∈ Q, σ C < σ D → ∀ e ∈ C, ∀ i ∈ D, f e < f i
  gap : ∀ C ∈ Q, ∀ a ∈ Z, ∃ r ∈ W, z r = a ∧
    ∀ D ∈ Q, ∀ e ∈ D, (f r < f e ↔ σ C ≤ σ D)

def ChooseWindow : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ)
      (z : E → RowType t), BasisOrder U X Y P t f → k ≤ P.ncard →
      ∃ Q W Z σ, Q.ncard = l ∧ Window P Q (ordinary X Y P) W f z Z σ

end GroupOptimization.GeneralDeltaIP.Grid
