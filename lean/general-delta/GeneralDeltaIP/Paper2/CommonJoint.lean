import GeneralDeltaChallenges.Paper2Common
import GeneralDeltaIP.Paper2.ModP
import GeneralDeltaIP.Intersection.Integral
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # A basis of the sum of the two lattices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)}

open Intersection

theorem points_le {L R : Submodule ℚ (ι → ℚ)} (h : L ≤ R) :
    integralPoints L ≤ integralPoints R := fun _ hy ↦ h (mem_integralPoints.mp hy)

theorem sup_le_sum (L R : Submodule ℚ (ι → ℚ)) :
    integralPoints L ⊔ integralPoints R ≤ integralPoints (L ⊔ R) :=
  sup_le (points_le le_sup_left) (points_le le_sup_right)

theorem relations_image :
    (relations L R).map (integralPoints (L ⊔ R)).subtype = integralPoints L ⊔ integralPoints R := by
  rw [relations,Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr (sup_le_sum _ _)]

theorem int_span {J : Type} (b : Basis J ℤ (integralPoints L)) :
    Submodule.span ℤ (Set.range fun i ↦ (b i).val) = integralPoints L := by
  change Submodule.span ℤ (Set.range ((integralPoints L).subtype ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

structure Joint (L R : Submodule ℚ (ι → ℚ)) (h a b : ℕ) where
  z : Basis (Fin h) ℤ (integralPoints (L ⊓ R))
  x : Basis (Fin h ⊕ Fin a) ℤ (integralPoints L)
  y : Basis (Fin h ⊕ Fin b) ℤ (integralPoints R)
  hx : ∀ i, (x (.inl i)).val = (z i).val
  hy : ∀ i, (y (.inl i)).val = (z i).val

theorem joint [Fintype ι] (L R : Submodule ℚ (ι → ℚ)) :
    ∃ h, Nonempty (Joint L R h (gap L R) (gap R L)) := by
  let z := finBasis ℤ (integralPoints (L ⊓ R))
  obtain ⟨a,e,x,hx⟩ := Intersection.extend (inf_le_left : L ⊓ R ≤ L) z
  obtain ⟨b,f,y,hy⟩ := Intersection.extend (inf_le_right : L ⊓ R ≤ R) z
  have ga : gap L R = a := by unfold gap; rw [← e,finrank_integralPoints]; omega
  have gb : gap R L = b := by unfold gap; rw [inf_comm,← f,finrank_integralPoints]; omega
  rw [ga,gb]
  exact ⟨_,⟨⟨z,x,y,hx,hy⟩⟩⟩

abbrev Idx (h a b : ℕ) := Fin h ⊕ Fin a ⊕ Fin b
namespace Joint

variable {h a b : ℕ} (U : Joint L R h a b)

def rows : Idx h a b → integralPoints (L ⊔ R) :=
  Sum.elim (fun i ↦ ⟨(U.z i).val,
      points_le (inf_le_left.trans le_sup_left) (U.z i).property⟩)
    (Sum.elim (fun i ↦ ⟨(U.x (.inr i)).val,points_le le_sup_left (U.x (.inr i)).property⟩)
      (fun i ↦ ⟨(U.y (.inr i)).val,points_le le_sup_right (U.y (.inr i)).property⟩))

def T := fromRows (display U.z) (fromRows (tail U.x) (tail U.y))

theorem values (i j) : U.T i j = ((U.rows i).val j : ℚ) := by
  rcases i with i | i | i <;> rfl

theorem span : Submodule.span ℤ (Set.range U.rows) = relations L R := by
  have hr : Set.range ((integralPoints (L ⊔ R)).subtype ∘ U.rows) =
      Set.range (fun i ↦ (U.x i).val) ∪ Set.range (fun i ↦ (U.y i).val) := by
    ext v
    constructor
    · rintro ⟨i|i|i,rfl⟩
      · exact Or.inl ⟨.inl i,U.hx i⟩
      · exact Or.inl ⟨.inr i,rfl⟩
      · exact Or.inr ⟨.inr i,rfl⟩
    · rintro (⟨i|i,rfl⟩|⟨i|i,rfl⟩)
      · exact ⟨.inl i,(U.hx i).symm⟩
      · exact ⟨.inr (.inl i),rfl⟩
      · exact ⟨.inl i,(U.hy i).symm⟩
      · exact ⟨.inr (.inr i),rfl⟩
  apply Submodule.map_injective_of_injective (integralPoints (L ⊔ R)).subtype_injective
  rw [relations_image,Submodule.map_span,← Set.range_comp,hr,Submodule.span_union,
      int_span,int_span]

variable [Fintype ι]

theorem independent : LinearIndependent ℚ U.T.row :=
  independent_joint U.z U.x U.y U.hx U.hy

theorem independent_Z : LinearIndependent ℤ U.rows := by
  let f := ((L ⊔ R).subtype.restrictScalars ℤ).comp (toRational (L ⊔ R))
  have eq : f ∘ U.rows = U.T.row := funext fun i ↦ funext fun j ↦ (U.values i j).symm
  apply LinearIndependent.of_comp f
  rw [eq]
  exact U.independent.restrict_scalars (by
    intro x y eq
    simpa using eq)

include U in
theorem dim : Fintype.card (Idx h a b) = finrank ℚ ↥(L ⊔ R) := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq L R
  rw [finrank_eq_card_basis (rationalBasis U.z),finrank_eq_card_basis (rationalBasis U.x),
    finrank_eq_card_basis (rationalBasis U.y)] at eq
  simp only [Idx,Fintype.card_sum] at eq ⊢
  omega

def basis : Basis (Idx h a b) ℤ (integralPoints (L ⊔ R)) :=
  (finBasis ℤ (integralPoints (L ⊔ R))).reindex (Fintype.equivFinOfCardEq
    (U.dim.trans (finrank_integralPoints _).symm)).symm

end Joint
end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
