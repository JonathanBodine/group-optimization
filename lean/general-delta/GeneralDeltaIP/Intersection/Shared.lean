import GeneralDeltaIP.Saturation.Basis
import GeneralDeltaChallenges.Intersection
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Extending the basis of the intersection in both spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix Module Saturation Submodule Cap

variable {ι J K A B : Type} {L X Y : Submodule ℚ (ι → ℚ)}

/-- Rational rows of an arbitrary integral lattice basis. -/
def display (b : Basis J ℤ (integralPoints L)) : Matrix J ι ℚ :=
  Matrix.of fun i j ↦ ((b i).val j : ℚ)

theorem display_span [Fintype ι] (b : Basis J ℤ (integralPoints L)) :
    span ℚ (Set.range (display b).row) = L := by
  have he : (display b).row = L.subtype ∘ rationalBasis b := by
    funext i
    rw [Function.comp_apply,rationalBasis_apply]
    rfl
  rw [he,Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]

def tail (b : Basis (K ⊕ A) ℤ (integralPoints X)) : Matrix A ι ℚ :=
  (display b).submatrix Sum.inr id

theorem decompose (z : Basis K ℤ (integralPoints L)) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) :
    fromRows (display z) (tail x) = display x := by
  ext (i | j) a
  · simp [display,hx]
  · rfl

theorem rows_union (Z : Matrix K ι ℚ) (P : Matrix A ι ℚ) :
    Set.range (fromRows Z P).row = Set.range Z.row ∪ Set.range P.row := by
  ext v
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem independent_joint [Fintype ι] [Fintype K] [Fintype A] [Fintype B]
    (z : Basis K ℤ (integralPoints (X ⊓ Y))) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (y : Basis (K ⊕ B) ℤ (integralPoints Y))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    LinearIndependent ℚ (fromRows (display z) (fromRows (tail x) (tail y))).row := by
  have h : span ℚ (Set.range (fromRows (display z) (fromRows (tail x) (tail y))).row) = X ⊔ Y := by
    have hu : Set.range (fromRows (display z) (fromRows (tail x) (tail y))).row =
        Set.range (display x).row ∪ Set.range (display y).row := by
      rw [← decompose z x hx,← decompose z y hy]
      simp only [rows_union]
      exact Set.union_union_distrib_left ..
    rw [hu,span_union,display_span,display_span]
  rw [linearIndependent_iff_card_eq_finrank_span]
  change _ = finrank ℚ ↥(span ℚ _)
  rw [h]
  have hi := finrank_sup_add_finrank_inf_eq X Y
  rw [finrank_eq_card_basis (rationalBasis x),finrank_eq_card_basis (rationalBasis y),
      finrank_eq_card_basis (rationalBasis z)] at hi
  simp only [Fintype.card_sum] at hi ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Intersection
