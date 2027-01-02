module

public import TrimodularChallenges.Recoloring
public import TrimodularChallenges.SignedSupport

/-! # Exterior descent and the rank-three coordinate restriction, §4 -/

@[expose] public section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Function Recoloring
open scoped Classical

/-- Lemma 4.2 (lem:exterior). The row k is zero on the forgotten
coordinates, so its evaluation on v is its evaluation on the projection.
The exterior lattice is the integer part of the real projection. -/
def ExteriorDescent : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (T : Matrix κ ι ℤ)
      (p : ℕ) (h : ι → ℤ) (x y z a b : ι → ℝ) (W₀ : ℝ),
    SignedSupportData T p h x y z a b W₀ →
    let S := support y ∪ support z
    (∀ v : ι → ℤ, realVec v ∈ null T → support v ⊆ S → (p : ℤ) ∣ h ⬝ᵥ v) ∧
    ∃ k : ι → ℤ, (∀ i ∈ S, k i = 0) ∧
      (∀ v : ι → ℤ, realVec v ∈ null T → k ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      ∀ q, Circuit ((null T).map (eraseOn S)) q → 0 ≤ q →
        ¬ (p : ℤ) ∣ k ⬝ᵥ q → 18 ≤ b ⬝ᵥ realVec q

/-- Lemma 4.4 (lem:k4). The parameters 0, 1, 2 are a, b, c. Each
orientation is fixed over the whole three-dimensional restriction. -/
def OppositeSignRestriction : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (T : Matrix κ ι ℤ) (a b : ι) (q r : ι → ℤ),
    T.IsTotallyUnimodular → Circuit (null T) q → Circuit (null T) r →
    q a * q b = 1 → r a * r b = -1 →
    ∃ S : Set ι, a ∈ S ∧ b ∈ S ∧ Module.finrank ℝ (restricted (null T) S) = 3 ∧
    ∃ P : (Fin 3 → ℝ) →ₗ[ℝ] (ι → ℝ),
      let copy := fun (i : ι) (f : (Fin 3 → ℝ) → ℝ) ↦
        (∀ t, P t i = f t) ∨ (∀ t, P t i = -f t)
      Injective P ∧ LinearMap.range P = restricted (null T) S ∧
      (∀ t, P t a = t 0) ∧ (∀ t, P t b = t 1) ∧
      (∀ i, (∀ t, P t i = 0) ∨ copy i (fun t ↦ t 0) ∨ copy i (fun t ↦ t 1) ∨
        copy i (fun t ↦ t 2) ∨ copy i (fun t ↦ t 2 + t 0) ∨
        copy i (fun t ↦ t 2 + t 1) ∨ copy i (fun t ↦ t 2 + t 0 + t 1)) ∧
      (∃ i, copy i (fun t ↦ t 2)) ∧ (∃ i, copy i (fun t ↦ t 2 + t 0)) ∧
      (∃ i, copy i (fun t ↦ t 2 + t 1)) ∧ (∃ i, copy i (fun t ↦ t 2 + t 0 + t 1))

end GroupOptimization.TrimodularIP
