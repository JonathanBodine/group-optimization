import GeneralDeltaChallenges.AstraWalksCells

/-! # Small directed cuts of walk lists (N.3) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

open Flow.Orders

variable (D : GainMultidigraph (Fin n) (Fin e) PUnit) (w : Fin e → ℚ)

def Radius (r : ℚ) := r = 1/8 ∨
  ∃ x y l, Follows D x l y ∧ (l.map w).sum = r ∧ ∀ k, Follows D x k y → r ≤ (k.map w).sum

def SparseCuts : Prop :=
  ∀ {n e : ℕ} (D : GainMultidigraph (Fin n) (Fin e) PUnit) (w : Fin e → ℚ),
    0 ≤ w → ∀ (C : ℕ) (W : List (Walk D)), W.length ≤ C →
    ((W.flatMap Walk.arcs).map w).sum ≤ C → ∀ (c : Fin n) (b : Bool),
    ∃ (r : ℚ) (A : Mask n), Radius D w r ∧ 1/8 ≤ r ∧ r ≤ 3/16 ∧
      (∀ x, x ∈ A ↔ if b then Within D w c x r else Within D w x c r) ∧
      hits D W A ≤ 33*C

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
