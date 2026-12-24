module

public import TrimodularChallenges.Gains
public import TrimodularChallenges.Tangent

/-! # Lemma 10.3 · Excluding a cheap vertex of height one -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Filter

/-- The list contains only the surviving leaf terms. On the face, the
designated gain is the sum of the leaf and anchor readings. The tangent
condition says that the negative change of the anchor sum is nonnegative.
The denominator-three property follows from the height, cost and slab
hypotheses, so it need not be supplied. -/
def TangentInstance.heightOneSetting (A : TangentInstance) : Prop :=
  ∃ (L : (Fin A.n → ℝ) →ₗ[ℝ] ℝ) (z : Fin A.n → ℝ) (j : A.κ) (B : Finset A.ι),
    MassData A.D A.F A.γ L z ∧ Packing A.D z A.r A.w ∧
    InQ3 A.D A.F A.v ∧
    (∀ d, InQ3 A.D A.F (A.v+d) → InQ3 A.D A.F (A.v-d) → d = 0) ∧
    A.onFace A.v ∧ gain A.F j A.v = 1 ∧ L A.v < 1/12 ∧
    (B.card = 1 ∨ B.card = 2) ∧
    (∀ i ∈ B, 0 < (realMat A.D *ᵥ A.v) i) ∧
    (∀ i ∈ A.J, (realMat A.D *ᵥ A.v) i = 0) ∧
    (∀ y, A.onFace y → gain A.F j y =
      (∑ i ∈ A.J, (realMat A.D *ᵥ y) i) + ∑ i ∈ B, (realMat A.D *ᵥ y) i) ∧
    (∀ y, A.onFace y → 0 ≤ A.tight y → ∑ i ∈ B, (realMat A.D *ᵥ y) i ≤ 0) ∧
    (∀ i, 0 < A.w i → A.onFace (realVec (A.r i)) ∧
      A.survives B (realVec (A.r i)) ∧ gain A.F j (realVec (A.r i)) = 1)

/-- The instance, including the ambient dimension, may vary along the sequence. -/
def ExcludeHeightOne : Prop :=
  ∀ A : ℕ → TangentInstance, (∀ k, (A k).heightOneSetting) →
    ¬ Tendsto (fun k ↦ ∑ i, (A k).w i) atTop atTop

end GroupOptimization.TrimodularIP
