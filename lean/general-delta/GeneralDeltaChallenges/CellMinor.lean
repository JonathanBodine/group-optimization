import GeneralDeltaChallenges.Pair
import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Test

/-! # The small-cell model under taking coordinate minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function
open scoped Classical

/-- The private domains are independent across cells. The public map on any
one cell takes values in the even subsets of at most three vertices. -/
def SmallCells {ι : Type} (J : Submodule (ZMod 2) (ι → ZMod 2)) (d : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
    (A : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    J = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
    ∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ d

def CellMinor : Prop :=
  ∀ {ι κ : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2))
    (Y : Submodule (ZMod 2) (κ → ZMod 2)) (d : ℕ),
    SmallCells J d → Minor J Y → SmallCells Y d

/-- With the comparison in the dual polarity, this is the last small-cell
step of the proof of the large-clique case. -/
def CellBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2)) (d : ℕ),
    SmallCells J d → InternalFour J → regularDistance J ≤ d + 3

end GroupOptimization.GeneralDeltaIP.Pair
