import GeneralDeltaChallenges.RegularSolver
import GeneralDeltaChallenges.Reduction
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Regularity.Distance
import GeneralDeltaIP.Saturation.Regular

/-! # From normalized minors to regular row matroids

The cap of the column space controls an actual rational representation.
In the cap-one case a TU presentation has precisely the same independent
row sets as the original matrix, even for a dependent family of columns.
-/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Finset

namespace Cap

variable {ι : Type} {r s : ℕ} {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}

/-- A dependence among columns of A survives any rational map carrying
these columns to those of B. -/
theorem indep_of_rowSpace_le (h : rowSpace B ≤ rowSpace A) (X : Set ι)
    (hi : LinearIndepOn ℚ (overQ B).col X) : LinearIndepOn ℚ (overQ A).col X := by
  obtain ⟨C,hC⟩ := factor h
  apply LinearIndepOn.of_comp C.mulVecLin
  rw [overQ,hC] at hi
  exact hi

variable [Fintype ι]

/-- Transpose the TU presentation, transferring independence both ways.
The new presentation may use a different number of columns. -/
theorem regularRows_of_atMost_one {M : Matrix ι (Fin r) ℤ}
    (h : AtMost (rowSpace Mᵀ) 1) : Regular.RegularRows (overQ M) := by
  obtain ⟨s,T,_,hT,ht,_⟩ := Saturation.exists_tu_presentation_of_atMost_one h
  refine ⟨s,Tᵀ,ht.transpose,fun X ↦ ?_⟩
  exact ⟨indep_of_rowSpace_le hT.2.ge X,indep_of_rowSpace_le hT.2.le X⟩

/-- The column space of a matrix of independent rows is the full label space. -/
theorem atMost_one_of_independent_rows {M : Matrix ι (Fin r) ℤ}
    (h : LinearIndependent ℚ (overQ M).row) : AtMost (rowSpace Mᵀ) 1 := by
  have he : rowSpace Mᵀ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [rowSpace,transpose_map,row_transpose,← rank_eq_finrank_span_cols,
      rank_eq_finrank_span_row,Module.finrank_pi]
    exact finrank_span_eq_card h
  rw [he,atMost_top_iff]

end Cap

namespace Instance

open Cap

variable {I : Instance} {k : ℕ}

/-- If all nonzero maximal minors have equal magnitude, the gcd divides
them down to units. There is no primitivity hypothesis on the columns. -/
theorem StrictlyModular.atMost_one (h : I.StrictlyModular)
    (hr : (overQ I.A).rank = I.n) : AtMost (rowSpace I.Aᵀ) 1 := by
  obtain ⟨d,hd⟩ := h
  have ha := presents_transpose I.A hr
  have eq (J) : magnitude I.Aᵀ J ≠ 0 → magnitude I.Aᵀ J = d := by
    rw [magnitude,← transpose_submatrix,det_transpose]
    exact fun hn ↦ hd J (Int.natAbs_ne_zero.mp hn)
  have hdiv : d ∣ content I.Aᵀ := by
    apply Finset.dvd_gcd
    intro J _
    by_cases hz : magnitude I.Aᵀ J = 0
    · rw [hz]; exact dvd_zero _
    rw [eq J hz]
  apply ha.atMost_iff.mpr
  intro J
  apply Nat.div_le_of_le_mul
  rw [mul_one]
  by_cases hz : magnitude I.Aᵀ J = 0
  · rw [hz]; exact Nat.zero_le _
  rw [eq J hz]
  exact Nat.le_of_dvd ha.content_pos hdiv

/-- Duality identifies strict modularity with the cap-one promise on the
rational dependencies. No bound is needed on the common magnitude here. -/
theorem strictlyModular_iff_kernel (hr : (overQ I.A).rank = I.n) :
    I.StrictlyModular ↔ AtMost I.kernel 1 := by
  rw [kernel,overQ,← transpose_map,← dual_rowSpace,atMost_dual_iff]
  refine ⟨fun h ↦ h.atMost_one hr,fun h ↦ ⟨content I.Aᵀ,fun J hj ↦ ?_⟩⟩
  have he : magnitude I.Aᵀ J = (I.A.submatrix J id).det.natAbs := by
    rw [magnitude,← transpose_submatrix,det_transpose]
  have hn : normalized I.Aᵀ J ≠ 0 :=
    (normalized_ne_zero_iff _ _).mpr (he ▸ Int.natAbs_ne_zero.mpr hj)
  have hu := (presents_transpose I.A hr).atMost_iff.mp h J
  rw [← he,← content_mul_normalized,show normalized I.Aᵀ J = 1 by omega,mul_one]

/-- In particular the strict case lies at distance zero. This is only a
one-way implication from a rational hypothesis to a binary one. -/
theorem StrictlyModular.distance_zero (h : I.StrictlyModular) (hr : (overQ I.A).rank = I.n) :
    d₂ I.kernel = 0 :=
  (Saturation.regular_modTwo_of_atMost_one ((strictlyModular_iff_kernel hr).mp h)).zero

/-- No rows need be removed from a regular representation. -/
theorem regularAfter_zero (h : Regular.RegularRows (overQ I.A)) : I.RegularAfter 0 := by
  refine ⟨∅,?_,?_⟩
  · exact (rank_le_card_height _).trans (by simp)
  obtain ⟨r,T,ht,he⟩ := h
  let f := (Subtype.val : ↥((∅ : Finset (Fin I.m))ᶜ) → Fin I.m)
  refine ⟨r,T.submatrix f id,ht.submatrix _ _,fun X ↦ ?_⟩
  have hf : Function.Injective f := Subtype.val_injective
  exact ⟨fun a ↦ ((he _).mp (LinearIndepOn.image_of_comp f (overQ I.A).row a)).comp_of_image
    hf.injOn,fun b ↦ ((he _).mpr (LinearIndepOn.image_of_comp f (overQ T).row b)).comp_of_image
    hf.injOn⟩

/-- Keep a row basis. The other rows have rank at most both the number
of columns and the number of rows outside that basis. -/
theorem regularAfter_of_dimensions (hr : (overQ I.A).rank = I.n)
    (hk : min I.n (I.m - I.n) ≤ k) : I.RegularAfter k := by
  obtain ⟨f,hf⟩ := (presents_transpose I.A hr).exists_ne_zero
  have hi := injective_of_magnitude_ne_zero hf
  let S := univ.image f
  have hs : S.card = I.n := by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  refine ⟨Sᶜ,le_trans (le_min ?_ ?_) hk,?_⟩
  · exact (rank_le_card_width _).trans (by simp)
  · exact (rank_le_card_height _).trans (by simp [hs])
  have hd : ((overQ I.A).submatrix f id).det ≠ 0 := by
    rw [magnitude,← transpose_submatrix,det_transpose] at hf
    have h : ((I.A.submatrix f id).det : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hf)
    rw [Int.cast_det] at h
    exact h
  have hS : LinearIndepOn ℚ (overQ I.A).row (Set.range f) :=
    (linearIndepOn_range_iff hi _).mpr (linearIndependent_rows_of_det_ne_zero hd)
  rw [compl_compl]
  apply regularRows_of_atMost_one (M := I.A.submatrix (Subtype.val : S → Fin I.m) id)
  apply atMost_one_of_independent_rows
  have he : (S : Set (Fin I.m)) = Set.range f := by simp [S]
  rw [← he] at hS
  exact hS

end Instance

end GroupOptimization.GeneralDeltaIP
