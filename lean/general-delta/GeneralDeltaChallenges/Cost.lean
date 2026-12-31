import GeneralDeltaChallenges.SparseRepair
import GeneralDeltaChallenges.Sum

/-! # The cost of replacing one shore

The minimum-size argument of c9bda9ed600fb6d0 uses the sum of both
codimensions so that independent pieces contribute additively.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

/-- Both sides pay the codimension of the intersection. -/
noncomputable def codimSum {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (U V : Submodule K E) : ℕ :=
  deficit U V + deficit V U

/-- Minimum sum of codimensions over regular comparisons on the same labels. -/
noncomputable def regularCost {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}

/-- Additivity, the section and projection lower bound, and the local
estimates for every optimal comparison at a regular projected shore. -/
def ComparisonCost : Prop :=
  (∀ {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (U V W : Submodule K E), codimSum U W ≤ codimSum U V + codimSum V W) ∧
  (∀ {K ι : Type} [Field K] [Fintype ι] (X : Set ι)
    (A B : Submodule K (X → K)) (C D : Submodule K (↥(Xᶜ) → K)),
    codimSum (cutSum X A C) (cutSum X B D) = codimSum A B + codimSum C D) ∧
  (∀ {K ι : Type} [Field K] [Fintype ι] (U R : Submodule K (ι → K)) (X : Set ι),
    codimSum (sectionSpace U X) (sectionSpace R X) +
      codimSum (project U Xᶜ) (project R Xᶜ) ≤ codimSum U R) ∧
  (∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    (∃ R, Regular R ∧ codimSum U R = regularCost U) ∧
    regularDistance U ≤ regularCost U ∧ regularCost U ≤ 2 * regularDistance U ∧
    (∀ a, regularCost U ≤ a ↔ ∃ R, Regular R ∧ codimSum U R ≤ a) ∧
    ∀ (R : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
      Regular R → codimSum U R = regularCost U → Regular (project U X) →
      let t := cutOrder U X
      codimSum U R ≤ t + codimSum (project U Xᶜ) (project R Xᶜ) ∧
      codimSum U R ≤ 2 * t + codimSum (sectionSpace U Xᶜ) (sectionSpace R Xᶜ) ∧
      codimSum (sectionSpace U X) (sectionSpace R X) ≤ t ∧
      codimSum (project U X) (project R X) ≤ 2 * t ∧
      cutOrder R X ≤ 4 * t)

end GroupOptimization.GeneralDeltaIP.Binary
