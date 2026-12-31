import GeneralDeltaChallenges.CellMinor

/-! # Graphic realization of small cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function
open scoped Classical

/-- An unsigned incidence column over the binary field. A single one
means that the other endpoint is a common ground vertex. -/
def EdgeMap {ι V : Type} (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  ∀ i : ι, Nat.card (support (M (Pi.single i 1))) ≤ 2

/-- Private codimension at most one needs only one more vertex.
The private bit tests membership, and the remaining entries give the
prescribed reading on the domain. -/
def LocalEdges : Prop :=
  ∀ {ι V : Type} [Fintype ι] [Fintype V] (A : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (W : Set V),
    Fintype.card ι ≤ 3 → Fintype.card ι ≤ finrank (ZMod 2) A + 1 →
    Nat.card W ≤ 3 → (∀ x ∈ A, ∑ v, f x v = 0) → (∀ x ∈ A, support (f x) ⊆ W) →
    ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
      (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
      A = LinearMap.ker r ∧ (∀ x ∈ A, g x = f x) ∧
      ∀ i : ι, Nat.card (support (g (Pi.single i 1))) +
        (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2

def GraphicKernel : Prop :=
  ∀ {ι V : Type} [Fintype ι] [Fintype V]
    (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    EdgeMap M → Regular (LinearMap.ker M)

def CellGraph : Prop :=
  ∀ {ι : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2)),
    SmallCells J 3 → InternalFour J → 6 ≤ Fintype.card ι →
    ∃ (V : Type) (_ : Fintype V) (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
      EdgeMap M ∧ J = LinearMap.ker M

end GroupOptimization.GeneralDeltaIP.Pair
