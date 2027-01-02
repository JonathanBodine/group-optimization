import Challenges.GroupConstrainedIP.IntegerData
import GroupOptimization.DeltaModularIP.Shared.Saturation.Basis
import Mathlib.Data.Set.Card

/-! # Comparing a saturated binary reduction with a regular space

Definitions for the structural comparison and the distance promise.
The TU comparison has exactly the same coordinate labels
and may have any number of rows. No witness is part of an IP instance.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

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

end GroupOptimization.DeltaModularIP.Shared

end

/-! # Coordinate minors on varying label sets

A step retains the subset S. Projection deletes the other coordinates.
Section forces them to zero first. Both operations retain the original
labels as subtypes. A simultaneous minor uses the same steps in both
fields, starting from the saturated binary reduction only once.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary

/-- Coordinate minors, including the zero-step minor. -/
inductive Minor {K ι : Type} [Field K] (U : Submodule K (ι → K)) :
    {κ : Type} → Submodule K (κ → K) → Prop where
  | refl : Minor U U
  | project {κ : Type} {V : Submodule K (κ → K)} (h : Minor U V) (S : Set κ) :
      Minor U (Binary.project V S)
  | sectionSpace {κ : Type} {V : Submodule K (κ → K)} (h : Minor U V) (S : Set κ) :
      Minor U (Binary.sectionSpace V S)

/-- Pair a rational minor with the binary minor on exactly the same labels.
The latter can differ from the saturated reduction of the former. -/
inductive PairedMinor {ι : Type} (L : Submodule ℚ (ι → ℚ)) :
    {κ : Type} → Submodule ℚ (κ → ℚ) → Submodule (ZMod 2) (κ → ZMod 2) → Prop where
  | refl : PairedMinor L L (Saturation.modTwo L)
  | project {κ : Type} {M : Submodule ℚ (κ → ℚ)} {N : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : PairedMinor L M N) (S : Set κ) :
      PairedMinor L (Binary.project M S) (Binary.project N S)
  | sectionSpace {κ : Type} {M : Submodule ℚ (κ → ℚ)}
      {N : Submodule (ZMod 2) (κ → ZMod 2)} (h : PairedMinor L M N) (S : Set κ) :
      PairedMinor L (Binary.sectionSpace M S) (Binary.sectionSpace N S)

end GroupOptimization.DeltaModularIP.Shared

/-! # The depth and minor tests

Each recursive call starts with a rational space and takes its own saturated
reduction. In particular the two children need not be obtained by taking
the same operations on the parent's binary space.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation

/-- Internal four-connectivity in either field, including the size condition. -/
def InternalFour {K ι : Type} [Field K] [Fintype ι] (L : Submodule K (ι → K)) : Prop :=
  4 ≤ Fintype.card ι ∧ ∀ S : Set ι,
    min 2 (min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι))) ≤ cutOrder L S ∧
    (4 ≤ Nat.card S → 4 ≤ Nat.card ↥(Sᶜ : Set ι) → 3 ≤ cutOrder L S)

/-- A low order in either field triggers the requirement. -/
def LowCut (w : ℕ) {ι : Type} (L : Submodule ℚ (ι → ℚ)) (S : Set ι) : Prop :=
  cutOrder L S ≤ w ∨ cutOrder (modTwo L) S ≤ w

end GroupOptimization.DeltaModularIP.Shared

/-! # Descent by the number of distinct normalized minors

The cut alternative in the reduction. A surviving
shore retains every spectral value under both operations. Its opposite
shore has totally unimodular row bases under both operations.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation

/-- A totally unimodular integral row basis of the rational space exists. -/
def HasTUBasis {ι : Type} (L : Submodule ℚ (ι → ℚ)) : Prop :=
  ∃ (r : ℕ) (B : Matrix (Fin r) ι ℤ), Presents B L ∧ B.IsTotallyUnimodular

end GroupOptimization.DeltaModularIP.Shared

/-! # Splitting off disjoint sections with private coordinate bases

Both sums use the actual
zero extensions of the section words, including the pinned residual.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation

namespace Splitting

variable {ι κ R : Type} {r : κ → ℕ}

/-- An ordered coordinate basis selects a nonsingular full minor of a
rational row basis written with denominators cleared. -/
def CoordinateBasis {n : ℕ} (L : Submodule ℚ (ι → ℚ)) (J : Fin n → ι) : Prop :=
  ∃ A : Matrix (Fin n) ι ℤ, Presents A L ∧ magnitude A J ≠ 0

open scoped Classical in
noncomputable def pad [Zero R] (S : Set ι) (x : S → R) (e : ι) : R :=
  if h : e ∈ S then x ⟨e, h⟩ else 0


end Splitting

open Splitting

end GroupOptimization.DeltaModularIP.Shared
