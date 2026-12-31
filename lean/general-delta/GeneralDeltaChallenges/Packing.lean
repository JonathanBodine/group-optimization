import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Sum
import GeneralDeltaChallenges.Triangular

/-!
# Packing nonregular binary summands

The packing bound in 2adcffdd0703a29d(2) allows Fano and dual Fano
summands. Here the test applies to arbitrary nonregular binary spaces.
The cap-three specialization concerns the saturated reduction, as distinct
from the physical reduction in a99b5ad95b383cc5(1).
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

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

/-- Allow any sequence of coordinate minors and any bijection of the
remaining labels with the labels of the direct sum. -/
def PackingBound : Prop :=
  ∀ {ι κ η : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (e : η ≃ κ) (s : ℕ),
    Minor U V → NonregularSum (copies V e) s → s ≤ sigma U ∧ sigma U ≤ tau U

/-- For every splitting of any minor of a saturated reduction at cap at
most three, at least one of the two summands is regular. -/
def CapThreePacking : Prop :=
  ∀ {ι κ η θ : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (e : η ⊕ θ ≃ κ)
    (X : Submodule (ZMod 2) (η → ZMod 2)) (Y : Submodule (ZMod 2) (θ → ZMod 2)),
    Cap.AtMost L 3 → Minor (modTwo L) V → copies V e = directSum X Y →
      Regular X ∨ Regular Y

end GroupOptimization.GeneralDeltaIP
