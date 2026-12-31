import Mathlib

/-!
# Choosing heights that separate a bounded number of vertices

The distance counts the total weight of cuts separating two vertices.
A height counts the adjusted weight of the cuts containing one vertex.
Only the number of vertices under consideration affects the constant.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

variable {V I : Type} [DecidableEq V] [Fintype I]

def cutDistance (S : I → Finset V) (w : I → ℝ) (x y : V) : ℝ :=
  ∑ i, if x ∈ S i ↔ y ∈ S i then 0 else w i

def cutHeight (S : I → Finset V) (u : I → ℝ) (x : V) : ℝ :=
  ∑ i, if x ∈ S i then u i else 0

def HeightSeparation : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      (S : I → Finset V) (w : I → ℝ), (∀ i, 0 ≤ w i) →
      ∀ A : Finset V, A.card ≤ k →
        ∃ u : I → ℝ, (∀ i, w i / 2 ≤ u i ∧ u i ≤ w i) ∧
          ∀ x ∈ A, ∀ y ∈ A, cutDistance S w x y ≤ C * |cutHeight S u x - cutHeight S u y|

end GroupOptimization.GeneralDeltaIP.Packing
