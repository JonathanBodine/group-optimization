import GeneralDeltaChallenges.Paper6Spectrum
import GeneralDeltaIP.Paper6.SignedUpper
import GeneralDeltaIP.Saturation.Basis

/-! # The minimum raw determinant exponent is the binary rank loss -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Cap Finset Function Module
open scoped Classical

variable {t m : ℕ} {A : Mat ℤ m t}

theorem liftIndependent {S : Set (Fin m)} (h : LinearIndepOn (ZMod 2) (binary A).row S) :
    LinearIndepOn ℚ (overQ A).row S := by
  let f : S → Vec ℚ t := (overQ A).row ∘ Subtype.val
  let g : S → Vec (ZMod 2) t := (binary A).row ∘ Subtype.val
  let U := Submodule.span ℚ (Set.range f)
  have sub : Submodule.span (ZMod 2) (Set.range g) ≤ Saturation.modTwo U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Saturation.mem_modTwo.mpr ⟨A i.val,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have le := Submodule.finrank_mono sub
  have ind : LinearIndependent (ZMod 2) g := h
  rw [finrank_span_eq_card ind,Saturation.finrank_modTwo] at le
  change LinearIndependent ℚ f
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank]
  exact le_antisymm le (finrank_range_le_card f)

theorem full_det (X : Mat ℤ t t) : LinearIndependent ℚ (overQ X).row ↔ X.det ≠ 0 := by
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,← show (X.det : ℚ) = (overQ X).det from Int.cast_det _, ne_eq,Int.cast_eq_zero]

theorem minimum (h : LinearIndependent ℚ (overQ A).col) :
    ∃ J : Fin t → Fin m, (A.submatrix J id).det ≠ 0 ∧
      (binary (A.submatrix J id)).rank = (binary A).rank := by
  obtain ⟨S,_,_,spanS,indS⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) (binary A).row) (Set.empty_subset Set.univ)
  obtain ⟨T,_,inc,spanT,indT⟩ := exists_linearIndepOn_extension
    (liftIndependent (A := A) indS) (Set.subset_univ S)
  rw [Set.image_univ] at spanT spanS
  have sT : Submodule.span ℚ ((overQ A).row '' T) =
      Submodule.span ℚ (Set.range (overQ A).row) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr spanT)
  have b : Fintype.card T = t := by
    have u := finrank_span_eq_card (show LinearIndependent ℚ
      ((overQ A).row ∘ (Subtype.val : T → Fin m)) from indT)
    rw [Set.range_comp,Subtype.range_coe] at u
    rw [← u, sT,← rank_eq_finrank_span_row,
      rank_eq_finrank_span_cols,finrank_span_eq_card h,Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq b
  let J : Fin t → Fin m := Subtype.val ∘ e.symm
  refine ⟨J,(full_det _).mp ?_,?_⟩
  · exact (show LinearIndependent ℚ ((overQ A).row ∘ (Subtype.val : T → Fin m))
      from indT).comp e.symm e.symm.injective
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  change finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ((binary A).row ∘ J))) = _
  rw [Set.range_comp,show Set.range J = T by unfold J; rw [e.symm.surjective.range_comp, Subtype.range_coe]]
  apply congrArg (fun U : Submodule (ZMod 2) (Vec (ZMod 2) t) ↦ finrank (ZMod 2) U)
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  exact (Submodule.span_le.mpr spanS).trans (Submodule.span_mono (Set.image_mono inc))

theorem loss_le (J : Fin t → Fin m) : loss A ≤ loss (A.submatrix J id) :=
  Nat.sub_le_sub_left (rank_submatrix_le (binary A) J id) _

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
