module

public import TrimodularChallenges.Border

/-! # Lemma 6.3 (lem:avoid) · Disjoint supports and recession faces -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Function
open scoped Classical

/-- An exposing form, normalized to minimum zero on the indicated set. -/
def ExposedAtZero {n : ℕ} (C E : Set (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ y ∈ C, 0 ≤ f y) ∧ ∀ y, y ∈ C ∧ f y = 0 ↔ y ∈ E

/-- In (a) the zero objective gives the whole unit fiber. In (b) use
any affine slice z + V of the cone. The site fiber takes V = ker X,
and a minimizing face further intersects V with the kernel of the cost.
The convex hull summands may be arbitrary sets of contributing points.
The extended segment has dimension two by the last assertion. -/
def DisjointRecessionFaces : Prop :=
  ∀ A : SiteSystem, A.Local →
  (∀ i ∈ A.I, ∀ r, A.Lift i r → ∀ c : (Fin A.n → ℝ) →ₗ[ℝ] ℝ,
    A.FiberMinimum c (realVec r) → ∀ j,
      (∀ u, A.Lift i u → c (realVec u) = c (realVec r) → -(A.F *ᵥ realVec u) j = 2/3) →
      ∀ a, PrimitiveExtremeRay A.D a → (∀ k ∈ A.I, (realMat A.D *ᵥ realVec a) k = 0) →
        c (realVec a) = 0 → -(A.F *ᵥ realVec a) j = -1 →
        Disjoint (support (A.D *ᵥ r)) (support (A.D *ᵥ a))) ∧
  (∀ {τ : Type} (S : Finset τ) (L : τ → Set (Fin A.n → ℝ))
      (z : Fin A.n → ℝ) (V : Submodule ℝ (Fin A.n → ℝ)),
    let C := {y | y - z ∈ V ∧ 0 ≤ realMat A.D *ᵥ y}
    (∀ y, y ∈ C ↔ ∃ v, (v ∈ V ∧ 0 ≤ realMat A.D *ᵥ v) ∧
      ∃ u : τ → Fin A.n → ℝ, (∀ j ∈ S, u j ∈ convexHull ℝ (L j)) ∧ y = v + ∑ j ∈ S, u j) →
    ∀ a, PrimitiveExtremeRay A.D a → realVec a ∈ V →
      (∀ j ∈ S, ∀ q ∈ L j, ∀ i, (realMat A.D *ᵥ realVec a) i ≠ 0 → (realMat A.D *ᵥ q) i = 0) →
      (∀ x ∈ C.extremePoints ℝ, ExposedAtZero C {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • realVec a}) ∧
      (∀ x y, x ≠ y → IsExtreme ℝ C (segment ℝ x y) →
        ExposedAtZero C {w | ∃ q ∈ segment ℝ x y, ∃ t : ℝ, 0 ≤ t ∧ w = q + t • realVec a} ∧
        ∀ s t : ℝ, s • (y-x) + t • realVec a = 0 → s = 0 ∧ t = 0))

end GroupOptimization.TrimodularIP
