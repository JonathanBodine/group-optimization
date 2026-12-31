import GeneralDeltaChallenges.Binary
import GeneralDeltaChallenges.Cap
import GeneralDeltaChallenges.Saturation
import Mathlib.Algebra.Field.ZMod

/-! # Splitting off disjoint sections with private coordinate bases

The Splitting paragraph of c388fcad589b5103. Both sums use the actual
zero extensions of the section words, including the pinned residual.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

namespace Splitting

variable {ι κ R : Type} {r : κ → ℕ}

/-- An ordered coordinate basis selects a nonsingular full minor of a
rational row basis written with denominators cleared. -/
def CoordinateBasis {n : ℕ} (L : Submodule ℚ (ι → ℚ)) (J : Fin n → ι) : Prop :=
  ∃ A : Matrix (Fin n) ι ℤ, Presents A L ∧ magnitude A J ≠ 0

/-- Labels surviving after all private coordinates are pinned and dropped. -/
def survivors (X : κ → Set ι) (J : ∀ i, Fin (r i) → X i) : Set ι :=
  {e | ∀ i j, e ≠ (J i j).val}

open scoped Classical in
noncomputable def pad [Zero R] (S : Set ι) (x : S → R) (e : ι) : R :=
  if h : e ∈ S then x ⟨e, h⟩ else 0

variable [Fintype κ] [CommRing R]

/-- Sum of the supported private words and the padded central word. -/
noncomputable def assemble (X : κ → Set ι) (Y : Set ι)
    (P : ∀ i, Submodule R (X i → R)) (C : Submodule R (Y → R))
    (p : (∀ i, P i) × C) : ι → R :=
  (∑ i, pad (X i) (p.1 i).val) + pad Y p.2.val

/-- Internal direct sum, stated through uniqueness and the exact image of addition. -/
def Splits (U : Submodule R (ι → R)) (X : κ → Set ι) (Y : Set ι)
    (P : ∀ i, Submodule R (X i → R)) (C : Submodule R (Y → R)) : Prop :=
  Function.Injective (assemble X Y P C) ∧ Set.range (assemble X Y P C) = (U : Set (ι → R))

end Splitting

open Splitting

/-- Arbitrary disjoint shores and arbitrary private bases of their cap-one
sections. No cap bound on the whole space or cut-order bound is needed. -/
def PrivateBasisSplitting : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ))
    (X : κ → Set ι) [∀ i, Fintype (X i)] (r : κ → ℕ) (J : ∀ i, Fin (r i) → X i),
    Pairwise (fun i j => Disjoint (X i) (X j)) →
    (∀ i, AtMost (sectionSpace L (X i)) 1) →
    (∀ i, CoordinateBasis (sectionSpace L (X i)) (J i)) →
    let Y := survivors X J
    let C := sectionSpace L Y
    Splits (integralPoints L) X Y (fun i => integralPoints (sectionSpace L (X i)))
      (integralPoints C) ∧
    Splits (modTwo L) X Y (fun i => modTwo (sectionSpace L (X i))) (modTwo C) ∧
    sectionSpace (modTwo L) Y = modTwo C

end GroupOptimization.GeneralDeltaIP
