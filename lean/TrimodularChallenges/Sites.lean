module

public import TrimodularChallenges.Thin

/-! # Support restriction and minimizing site sums · Lemmas 5.2 and 5.3 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Function Filter
open scoped Classical

/-- P lifts the reduced coordinates to the original space. Keep exactly
the rows active on v. Even if the new character vanishes, all minor bounds
and the lattice and ray correspondences are retained. -/
def RestrictionToSupportFace : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ v : Fin n → ℤ),
    MassRows D F γ → 0 ≤ realMat D *ᵥ realVec v →
    (∀ i, |(stacked D F *ᵥ realVec v) i| ≤ 13) →
    (∀ w : Fin n → ℤ, OnSupportFace D (realVec v) (realVec w) →
      InQ3 D F (realVec w) → ¬ TargetResidue γ w) →
    let S := support (D *ᵥ v)
    ∃ (s : ℕ) (P : Matrix (Fin n) (Fin s) ℤ) (Y : Fin s → ℤ),
      let D' := (D * P).submatrix (Subtype.val : S → ι) id
      let F' := F * realMat P
      let γ' := γ ᵥ* P
      P *ᵥ Y = v ∧
      Set.BijOn (P *ᵥ ·) Set.univ {x | support (D *ᵥ x) ⊆ S} ∧
      Set.BijOn (realMat P *ᵥ ·) {x | 0 ≤ realMat D' *ᵥ x}
        {y | OnSupportFace D (realVec v) y} ∧
      (∀ x, InQ3 D' F' x ↔ InQ3 D F (realMat P *ᵥ x)) ∧
      (∀ r, PrimitiveExtremeRay D' r ↔ PrimitiveExtremeRay D (P *ᵥ r)) ∧
      RoundingRows D' F' γ' ∧
      (∀ t (i : Fin t → S ⊕ κ) (j : Fin t → Fin s),
        |((stacked D' F').submatrix i j).det| ≤ 1) ∧
      (∀ i, 1 ≤ (D' *ᵥ Y) i ∧ (D' *ᵥ Y) i ≤ 13) ∧
      (∀ i, |(F' *ᵥ realVec Y) i| ≤ 13) ∧
      (∀ w : Fin s → ℤ, InQ3 D' F' (realVec w) → ¬ TargetResidue γ' w) ∧
      (∀ r, PrimitiveExtremeRay D' r → ¬ TargetResidue γ' r) ∧
      ((∀ r, ¬ Charged γ' r) ∨ MassRows D' F' γ') ∧
      ∀ l : Multiset (Fin n → ℤ), (∀ r ∈ l, PrimitiveExtremeRay D r) → l.sum = v →
        ∃ l' : Multiset (Fin s → ℤ), (∀ r ∈ l', PrimitiveExtremeRay D' r) ∧
          l'.sum = Y ∧ (l'.filter (Charged γ')).card = (l.filter (Charged γ)).card ∧
          l'.map (fun r ↦ P *ᵥ r) = l

/-- The first clause quantifies over every minimizing form. The sequence
clause holds for every display of that form, even without minimality, and
allows all dimensions, positions and decompositions to vary. -/
def MinimizingSumOfPositions : Prop :=
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ Y : Fin n → ℤ) (B : ℝ),
    MassRows D F γ → 1 ≤ B → (∀ i, 1 ≤ (D *ᵥ Y) i ∧ ((D *ᵥ Y) i : ℝ) ≤ B) →
    (∀ r, PrimitiveExtremeRay D r → ¬ TargetResidue γ r) →
    let minimal := fun H ↦ HeightCandidate D γ H ∧
      ∀ a, HeightCandidate D γ a → H ⬝ᵥ Y ≤ a ⬝ᵥ Y
    (∃ H, minimal H) ∧ ∀ H, minimal H →
      ∃ I : Finset ι, H = ∑ i ∈ I, D.row i ∧
        (∀ i ∈ I, ∃ r, PrimitiveExtremeRay D r ∧ (D *ᵥ r) i = 1 ∧
          ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0) ∧
        LinearIndependent ℝ (fun i : I ↦ realMat D i.val) ∧
        ∀ r, PrimitiveExtremeRay D r → (H ⬝ᵥ r) % 3 = 0 ∨ (H ⬝ᵥ r) % 3 = 1) ∧
  (∀ (B : ℝ) {ι κ : ℕ → Type} [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)] {n : ℕ → ℕ}
    (D : ∀ t, Matrix (ι t) (Fin (n t)) ℤ) (F : ∀ t, Matrix (κ t) (Fin (n t)) ℝ)
    (γ Y H : ∀ t, Fin (n t) → ℤ) (I : ∀ t, Finset (ι t))
    (l : ∀ t, Multiset (Fin (n t) → ℤ)),
    (∀ t, MassRows (D t) (F t) (γ t)) →
    (∀ t i, (((D t *ᵥ Y t) i : ℤ) : ℝ) ≤ B) →
    (∀ t, HeightCandidate (D t) (γ t) (H t)) →
    (∀ t, H t = ∑ i ∈ I t, (D t).row i) →
    (∀ t, ∀ r ∈ l t, PrimitiveExtremeRay (D t) r) → (∀ t, (l t).sum = Y t) →
    Tendsto (fun t ↦ ((l t).filter (Charged (γ t))).card) atTop atTop →
    Tendsto (fun t ↦ (I t).card) atTop atTop)

end GroupOptimization.TrimodularIP
