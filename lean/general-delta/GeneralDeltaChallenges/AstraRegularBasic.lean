import GeneralDeltaChallenges.Paper2Metric
import GeneralDeltaChallenges.Glue
import GeneralDeltaChallenges.FlagConcat
import GeneralDeltaChallenges.FlagDual
import GeneralDeltaChallenges.TangleClosure

/-! # Binary operations and reduction laws, §§5–6 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Saturation Cap Module Paper.S3 GroupOptimization.GeneralDeltaIP.Flag

/-- Follow the original labels of an arbitrary sequence of coordinate minors. -/
inductive OnLabels {E : Type} (U : Submodule (ZMod 2) (E → ZMod 2)) :
    {F : Type} → Submodule (ZMod 2) (F → ZMod 2) → (F → E) → Prop where
  | refl : OnLabels U U id
  | proj {F : Type} {V : Submodule (ZMod 2) (F → ZMod 2)} {f : F → E}
      (h : OnLabels U V f) (S : Set F) : OnLabels U (project V S) (f ∘ Subtype.val)
  | sect {F : Type} {V : Submodule (ZMod 2) (F → ZMod 2)} {f : F → E}
      (h : OnLabels U V f) (S : Set F) : OnLabels U (sectionSpace V S) (f ∘ Subtype.val)

def CutRestriction : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U : Submodule (ZMod 2) (E → ZMod 2))
    (V : Submodule (ZMod 2) (F → ZMod 2)) (f : F → E),
    OnLabels U V f → ∀ X, cutOrder V (f ⁻¹' X) ≤ cutOrder U X

def SumClosure : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] {U : Submodule (ZMod 2) (E → ZMod 2)}
    {V : Submodule (ZMod 2) (F → ZMod 2)}, Regular U → Regular V → Regular (directSum U V)

/-- 5.2. Includes the linear-map and intersection inequalities over arbitrary fields. -/
def Basic : Prop :=
  Paper.S2.MetricLaws ∧ SumClosure ∧ CutRestriction ∧ Dual ∧ Concat ∧ Monotonicity ∧
  ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)),
    (Regular U → Regular (dual U)) ∧ regularDistance (dual U) = regularDistance U ∧
    (∀ X, cutOrder (dual U) X = cutOrder U X) ∧
    ∀ {F : Type} (V : Submodule (ZMod 2) (F → ZMod 2)), Minor U V →
      (Regular U → Regular V) ∧ regularDistance V ≤ regularDistance U

/-- 5.3. The basis is indexed by the same arbitrary label type. -/
def Reduction : Prop :=
  Paper.S2.SaturatedDuality ∧ ValuationLaws ∧
  ∀ {E I : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    (rho L = 1 → Regular (modTwo L)) ∧
    ∀ b : Basis I ℤ (integralPoints L), ∃ c : Basis I (ZMod 2) (modTwo L),
      ∀ i e, (c i).val e = ((b i).val e : ZMod 2)

/-- 5.4. The two equalities in ValuationDrop identify the rank loss as a codimension. -/
def Drop : Prop :=
  ValuationDrop ∧ ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E),
    cutOrder (modTwo L) S ≤ cutOrder L S ∧ cutOrder L S ≤ cutOrder (modTwo L) S + 2 * nu L

/-- 6.1. -/
def Sums : Prop :=
  SumClosure ∧ EdgeGluing ∧ TriangleGluing ∧
  ∀ {E : Type} [Fintype E] {U : Submodule (ZMod 2) (E → ZMod 2)},
    Regular U → ∀ i, Regular (parallelExtension U i)

/-- B.K. Uses the stronger inclusive order bound and permits b = 0. -/
def SmallCuts : Prop := Orientation ∧ TangleClosure

end GroupOptimization.GeneralDeltaIP.Astra.Regular
