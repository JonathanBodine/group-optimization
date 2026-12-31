import GeneralDeltaChallenges.Cost
import GeneralDeltaChallenges.Saturation
import GeneralDeltaChallenges.Cap

/-! # A decreasing budget for cuts in a rational space and its binary comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2))

def score := 2 * rho L + codimSum (modTwo L) W

def exactSide (L : Submodule ℚ (ι → ℚ)) (W : Submodule (ZMod 2) (ι → ZMod 2)) :=
  rho L = 1 ∧ modTwo L = W

def clean (X : Set ι) :=
  exactSide (project L X) (project W X) ∧ exactSide (sectionSpace L X) (sectionSpace W X)

def slice {K : Type} [Field K] (U : Submodule K (ι → K)) (X : Set ι) (pin : Bool) :=
  if pin then sectionSpace U X else project U X

def fallback (X : Set ι) (pin : Bool) :=
  if pin then ¬ exactSide (project L Xᶜ) (project W Xᶜ)
  else ¬ exactSide (sectionSpace L Xᶜ) (sectionSpace W Xᶜ)

def Drop : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (pin : Bool),
    fallback L W X pin → score (slice L X pin) (slice W X pin) < score L W

def WidthBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
    cutOrder L X ≤ cutOrder W X + 2 * score L W

end GroupOptimization.GeneralDeltaIP.DisplayTree
