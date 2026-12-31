import GeneralDeltaChallenges.Binary
import GeneralDeltaChallenges.Cap
import GeneralDeltaChallenges.Saturation
import Challenges.GroupConstrainedIP.IntegerData

/-! # Comparing a saturated binary reduction with a regular space

Definitions for the structural part of c9bda9ed600fb6d0 and the promise in
9e0a563e0a7abc2f(2). The TU comparison has exactly the same coordinate labels
and may have any number of rows. No witness is part of an IP instance.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

namespace Binary

variable {ι : Type}

/-- Binary row span of an integer matrix, without saturating its rows. -/
def rowSpace {r : ℕ} (T : Matrix (Fin r) ι ℤ) : Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (T.map (Int.castRingHom (ZMod 2))).row)

/-- The witness is a totally unimodular integer matrix on the given labels. -/
def Regular (U : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∃ (r : ℕ) (T : Matrix (Fin r) ι ℤ), T.IsTotallyUnimodular ∧ rowSpace T = U

/-- Minimum distance to a regular binary space. Existence of a minimizer is
proved separately using the zero comparison. -/
def regularDistance (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ R, Regular R ∧ distance U R = k}

end Binary

/-- Distance of the saturated binary reduction, denoted by d₂ in the source. -/
def d₂ {ι : Type} (L : Submodule ℚ (ι → ℚ)) : ℕ :=
  Binary.regularDistance (Saturation.modTwo L)

/-- One constant works on *all* finite label sets, including the empty one. -/
def BoundedDistanceAt (D : ℕ) : Prop :=
  ∃ a : ℕ, ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D → d₂ L ≤ a

/-- The existence part of the regular comparison theorem. Its algorithmic
recovery assertion is a separate problem. -/
def BoundedDistance : Prop := ∀ D : ℕ, 1 ≤ D → BoundedDistanceAt D

end GroupOptimization.GeneralDeltaIP
