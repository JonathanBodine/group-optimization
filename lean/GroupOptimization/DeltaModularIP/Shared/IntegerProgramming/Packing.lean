import GroupOptimization.DeltaModularIP.Shared.Binary.LinearWidth
import GroupOptimization.DeltaModularIP.Shared.Triangular.Pairing

/-!
# Packing nonregular binary summands

The packing bound allows Fano and dual Fano
summands. Here the test applies to arbitrary nonregular binary spaces.
The cap-three specialization concerns the saturated reduction, as distinct
from the physical reduction.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Replication Saturation

namespace Triangular

variable {ι : Type} [Fintype ι] {r k : ℕ}

/-- Require disjoint supports below the diagonal as well. Pairing values
below the diagonal remain unrestricted. -/
structure FullList (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod 2) (t : Fin k → Fin r → ZMod 2) : Prop extends IsList A x t where
  cross : ∀ i j, Apart (x i) (cocycle A (t j))

def fullLength (A : Matrix (Fin r) ι ℤ) : ℕ :=
  sSup {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, FullList A x t}

/-- Minimum fully cross-disjoint length over all lifts of bases. -/
def sigma (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = m}

end Triangular

/-- A right-associated direct sum of exactly s nonregular spaces.
The zero-fold sum has no labels. -/
inductive NonregularSum : {ι : Type} → Submodule (ZMod 2) (ι → ZMod 2) → ℕ → Prop where
  | zero {ι : Type} [IsEmpty ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) : NonregularSum U 0
  | one {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : ¬ Regular U) :
      NonregularSum U 1
  | cons {ι κ : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
      {V : Submodule (ZMod 2) (κ → ZMod 2)} {s : ℕ}
      (h : ¬ Regular U) (hs : NonregularSum V s) : NonregularSum (directSum U V) (s + 1)

open Triangular

end GroupOptimization.DeltaModularIP.Shared

end

/-! # Represented minors up to a bijection of the remaining coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared

/-- Each minor operation uses the original coordinate subtypes. The last
bijection lets the target use its own labels, such as the edges of a grid. -/
def HasMinor {K ι κ : Type} [Field K] (U : Submodule K (ι → K))
    (V : Submodule K (κ → K)) : Prop :=
  ∃ (η : Type) (W : Submodule K (η → K)), Minor U W ∧ ∃ e : κ ≃ η, Replication.copies W e = V

end GroupOptimization.DeltaModularIP.Shared
