import GeneralDeltaChallenges.Regularity

/-! # Coordinate minors on varying label sets

A step retains the subset S. Projection deletes the other coordinates.
Section forces them to zero first. Both operations retain the original
labels as subtypes. A simultaneous minor uses the same steps in both
fields, starting from the saturated binary reduction only once.
-/

namespace GroupOptimization.GeneralDeltaIP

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

end GroupOptimization.GeneralDeltaIP
