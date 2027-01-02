module

public import TrimodularChallenges.Positions

/-!
# Theorem 1.3 · Weight of charged rays

The cone and its primitive generators are in the original coordinates.
The common reduction is a row over ℤ/3ℤ. A separate finite index type
for representations allows the same ray to occur more than once.
-/

@[expose] public section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix

def ChargedRayWeight : Prop :=
  ∃ R : ℤ, 2 ≤ R ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ZMod 3),
    (∀ j : Fin n, ∃ i : ι, ∀ k, D i k = if j = k then 1 else 0) →
    Nonempty κ →
    (∀ s : ℕ, ∀ (I : Fin s ↪ ι ⊕ κ) (J : Fin s ↪ Fin n),
      |(((realMat D).fromRows F).submatrix I J).det| ≤ 1) →
    γ ≠ 0 →
    (∀ i j, ∃ a : ℤ, 3 * F i j = (a : ℝ) ∧ (a : ZMod 3) = γ j) →
    let Q₃ := {y : Fin n → ℝ |
      (∀ i, 0 ≤ (realMat D *ᵥ y) i ∧ (realMat D *ᵥ y) i ≤ 1) ∧
      (∀ i, -(1/3 : ℝ) ≤ (F *ᵥ y) i ∧ (F *ᵥ y) i ≤ 2/3)}
    ∀ (L z : Fin n → ℝ), (∀ y, 0 ≤ realMat D *ᵥ y → 0 ≤ L ⬝ᵥ y) →
    z ∈ Q₃ → L ⬝ᵥ z ≤ 2 →
    (¬ ∃ y : Fin n → ℤ, realVec y ∈ Q₃ ∧
      γ ⬝ᵥ (fun j ↦ (y j : ZMod 3)) = 2 ∧ L ⬝ᵥ realVec y ≤ 1) →
    ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
      0 ≤ w → (∀ i, 0 < w i → PrimitiveExtremeRay D (r i)) →
      (∑ i, w i • realVec (r i)) = z →
      (∑ i, if γ ⬝ᵥ (fun j ↦ (r i j : ZMod 3)) ≠ 0 then w i else 0) ≤ (R : ℝ)

end GroupOptimization.TrimodularIP
