import TrimodularIP.Sites.Transport
import TrimodularIP.Representatives.Coordinates
import TrimodularIP.Structure.CircuitRow
import TrimodularIP.Reduction.SmallMatrix

/-!
# Lemma 5.2, choosing an adapted basis

Pick a coordinate basis on the restricted subspace first. A full minor
using just that basis and the deleted rows makes the visible columns
of the inverse vanish on every deleted position. This construction
includes the zero-dimensional face.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}



variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

namespace Face

variable {S : Set ι} {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ}

theorem adapted_rows (h : MassRows D F γ) (S : Set ι) :
    ∃ f : Fin n → ι, IsUnit (D.submatrix f id).det ∧
      ∀ x ∈ columns D, (∀ j, f j ∉ S → x (f j) = 0) → support x ⊆ S := by
  let W := inside (columns D) S
  have hs : Separates W S := by
    intro x hx he
    ext i
    by_contra hn
    exact hn (he _ ((mem_inside.mp hx).2 hn))
  obtain ⟨B,hB,hc⟩ := chooseBasis (unit_inside (UnitSpace.of_columns h.tu) S) hs
  let A := B ∪ Sᶜ
  let R := (realMat D).submatrix (Subtype.val : A → ι) id
  have hinj : Injective R.mulVec := by
    intro x y he
    apply h.rounding.injective
    apply sub_eq_zero.mp
    have hz (i : ι) (hi : i ∈ A) :
        (realMat D *ᵥ x - realMat D *ᵥ y) i = 0 :=
      sub_eq_zero.mpr (congrFun he (⟨i,hi⟩ : A))
    refine hc.sep _ (mem_inside.mpr ⟨(columns D).sub_mem ⟨x,rfl⟩ ⟨y,rfl⟩,?_⟩)
      (fun i hi ↦ hz i (.inl hi))
    intro i hi
    by_contra hn
    exact hi (hz i (.inr hn))
  obtain ⟨e,he⟩ := (BinaryMatroids.independent_iff_square R).mp (mulVec_injective_iff.mp hinj)
  let f : Fin n → ι := Subtype.val ∘ e
  have hf : orderedDet D f ≠ 0 := by
    intro hz
    apply he
    change ((realMat D).submatrix f id).det = 0
    rw [← cast_orderedDet,hz,Int.cast_zero]
  have hu : IsUnit (D.submatrix f id).det := by
    have hle := (Polyhedra.sign_iff_abs_le _).mp (h.tu n f id (injective_of_det hf) injective_id)
    change (D.submatrix f id).det ≠ 0 at hf
    have := abs_le.mp hle
    apply Int.isUnit_iff.mpr
    omega
  refine ⟨f,hu,fun x hx hz ↦ ?_⟩
  choose q hq he' hoff using (fun j : B ↦ hc.col j j.property)
  let y := ∑ j : B, x j • realVec (q j)
  have hy : y ∈ W := W.sum_mem fun j _ ↦ W.smul_mem _ (hq j).elementary.mem
  obtain ⟨hm,hs⟩ := mem_inside.mp hy
  have eq : x = y := by
    apply rows_ext hf hx hm
    intro j
    rcases (show f j ∈ A from (e j).property) with hb | hn
    · unfold y
      rw [Finset.sum_apply,sum_eq_single (⟨f j,hb⟩ : B)]
      · have : q ⟨f j,hb⟩ (f j) = 1 := he' _
        simp [this]
      · intro k _ hne
        simp [hoff k _ hb (fun h ↦ hne (Subtype.ext h.symm))]
      · simp
    · rw [hz j hn]
      exact (not_ne_iff.mp (fun hh ↦ hn (hs hh))).symm
  rwa [eq]

/-- Coordinates on the support subspace, together with the matrix lifting
them into the original ambient lattice. -/
structure Chart (D : Matrix ι (Fin n) ℤ) (S : Set ι) (P : Matrix (Fin n) (Fin s) ℤ)
    (u : Fin s → S) : Prop where
  section_eq : ∀ x, ∀ j, (realMat D *ᵥ (realMat P *ᵥ x)) (u j) = x j
  supported : ∀ x, support (realMat D *ᵥ (realMat P *ᵥ x)) ⊆ S
  inverse : ∀ y, support (realMat D *ᵥ y) ⊆ S →
    realMat P *ᵥ (fun j ↦ (realMat D *ᵥ y) (u j)) = y

theorem build_chart (h : MassRows D F γ) (S : Set ι) :
    ∃ (s : ℕ) (P : Matrix (Fin n) (Fin s) ℤ) (u : Fin s → S), Chart D S P u ∧
      SquareMinorBound (stacked D F * realMat P) 1 := by
  obtain ⟨f,hf,hs⟩ := adapted_rows h S
  let B := D.submatrix f id
  let A := {j : Fin n // f j ∈ S}
  let e := (Fintype.equivFin A).symm
  let J := Subtype.val ∘ e
  let P := (B⁻¹).submatrix id J
  let u := fun i ↦ (⟨f (J i),(e i).property⟩ : S)
  have hrow (j : Fin n) (k : Fin (Fintype.card A)) :
      (realMat D * realMat P) (f j) k = if j = J k then 1 else 0 := by
    have hprod : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hf
    rw [← realMat_product]
    change ((B * B⁻¹) j (J k) : ℝ) = _
    rw [hprod,Matrix.one_apply]
    simp
  have hsec (x) (i) : (realMat D *ᵥ (realMat P *ᵥ x)) (u i) = x i := by
    rw [mulVec_mulVec]
    have hinj : Injective J := Subtype.val_injective.comp e.injective
    simp [u,mulVec,dotProduct,hrow,hinj.eq_iff,ite_mul]
  have hzero (x) (j) (hj : f j ∉ S) :
      (realMat D *ᵥ (realMat P *ᵥ x)) (f j) = 0 := by
    rw [mulVec_mulVec]
    have hn (k) : j ≠ J k := fun h ↦ hj (h.symm ▸ (show f (J k) ∈ S from (e k).property))
    simp [mulVec,dotProduct,hrow,hn]
  refine ⟨_,P,u,⟨hsec,fun x ↦ hs _ ⟨_,rfl⟩ (hzero x),?_⟩,?_⟩
  · intro y hy
    apply h.rounding.injective
    apply rows_ext (show orderedDet D f ≠ 0 from hf.ne_zero) ⟨_,rfl⟩ ⟨_,rfl⟩
    intro j
    simp only [mulVecLin_apply]
    by_cases hj : f j ∈ S
    · obtain ⟨i,hi⟩ := e.surjective (⟨j,hj⟩ : A)
      have hji : f j = u i := by simp [u,J,hi]
      rw [hji,hsec]
    · rw [hzero _ _ hj]
      exact (not_ne_iff.mp (fun hn ↦ hj (hy hn))).symm
  · have hB : SignedRows (stacked D F) (realMat B) :=
      fun i ↦ ⟨.inl (f i),1,abs_one,fun _ ↦ (one_mul _).symm⟩
    have hfull : FullMinorBound (stacked D F) 1 := h.rounding.minor
    have hb : |(realMat B).det| = 1 := det_unit_abs hf
    have hinv : realMat B⁻¹ * realMat B = 1 := by
      rw [← realMat_product,nonsing_inv_mul _ hf]
      ext i j; simp [realMat,Matrix.one_apply]
    have hb' := hfull.tableau (by norm_num) (abs_pos.mp (hb.trans_gt zero_lt_one)) hB
      (S := stacked D F * realMat B⁻¹) (by
        rw [Matrix.mul_assoc,hinv,Matrix.mul_one]; exact SignedRows.refl _)
    rw [hb,div_one] at hb'
    intro k I K
    exact hb' k I (J ∘ K)

end Face
end GroupOptimization.TrimodularIP.Sites
