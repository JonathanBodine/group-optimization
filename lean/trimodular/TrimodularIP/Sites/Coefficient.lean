import TrimodularIP.Sites.Border

/-! # Coefficients of a minimal cancellation -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

theorem basis (h : LocalData D F γ I) :
    ∃ f : Fin n → ι, IsUnit (D.submatrix f id).det ∧ ∀ i ∈ I, ∃ k, f k = i := by
  obtain ⟨f,hf,hs⟩ := Face.adapted_rows h.rows (↑I : Set ι)ᶜ
  refine ⟨f,hf,fun i hi ↦ ?_⟩
  obtain ⟨r,_,hr,ho⟩ := h.lifts i hi
  by_contra! hn
  have hz (j) (hj : f j ∉ (↑I : Set ι)ᶜ) : (realMat D *ᵥ realVec r) (f j) = 0 := by
    rw [← realVec_mulVec,realVec_apply,ho _ (by simpa using hj) (hn j),Int.cast_zero]
  exact hs _ ⟨_,rfl⟩ hz (show i ∈ support (realMat D *ᵥ realVec r) by
    rw [← realVec_mulVec];simp [hr]) hi

variable [Fintype κ] {q : Index ι κ → ℤ}

theorem coefficient (h : LocalData D F γ I) (hq : Cancellation D F I q)
    {i : ι} (hi : i ∈ I) {x : Fin n → ℝ}
    (hx : ∀ j ∈ I, (realMat D *ᵥ x) j = if j = i then 1 else 0) :
    |reading D F q x| ≤ 1 := by
  obtain ⟨f,hf,hs⟩ := basis h
  obtain ⟨k,hk⟩ := hs i hi
  let B := D.submatrix f id
  let P := B⁻¹
  let Q := rows D F * realMat P
  let S := {j | f j ∉ I}
  have hinv : realMat P * realMat B = 1 := by
    rw [← realMat_product,nonsing_inv_mul _ hf]
    ext i j; simp [realMat,Matrix.one_apply]
  have hrow (j l) : (realMat D *ᵥ realVec (P.col j)) (f l) =
      if l = j then 1 else 0 := by
    rw [← realVec_mulVec]
    change ((B * P) l j : ℝ) = _
    rw [mul_nonsing_inv B hf,Matrix.one_apply]
    simp
  have hb : SquareMinorBound Q 1 := by
    apply signed_bounds
    have hB : SignedRows (stacked D F) (realMat B) :=
      fun i ↦ ⟨.inl (f i),1,abs_one,fun _ ↦ (one_mul _).symm⟩
    have hfull : FullMinorBound (stacked D F) 1 := h.rows.rounding.minor
    have hb : |(realMat B).det| = 1 := det_unit_abs hf
    have ht := hfull.tableau (by norm_num) (abs_pos.mp (hb.trans_gt zero_lt_one)) hB
      (S := stacked D F * realMat P) (by
        rw [Matrix.mul_assoc,hinv,Matrix.mul_one]; exact SignedRows.refl _)
    rwa [hb,div_one] at ht
  have hker (j) (hj : j ∈ S) : realVec (P.col j) ∈ kernel D I := by
    rw [mem_kernel]
    intro l hl
    obtain ⟨t,rfl⟩ := hs l hl
    rw [hrow,ite_eq_right (fun e : t = j ↦ hj (e ▸ hl))]
  have hint (j) (hj : j ∈ S) (a : Index ι κ) : ∃ z : ℤ, Q a j = (z : ℝ) := by
    change ∃ z : ℤ, (rows D F *ᵥ realVec (P.col j)) a = (z : ℝ)
    rw [eval]
    rcases a with ⟨a|a,b⟩
    · have he : (stacked D F *ᵥ realVec (P.col j)) (.inl a) = ((D *ᵥ P.col j) a : ℝ) :=
        congrFun (realVec_mulVec D (P.col j)).symm a
      rw [he]
      cases b
      · exact ⟨-(D *ᵥ P.col j) a,by simp⟩
      · exact ⟨_,rfl⟩
    · obtain ⟨t,ht⟩ := loose_integral h _ (hker j hj) a
      change (stacked D F *ᵥ realVec (P.col j)) (.inr a) = _ at ht
      rw [ht]
      cases b
      · exact ⟨-t,by simp⟩
      · exact ⟨_,rfl⟩
  have ho (v) : v ∈ orth (freeSpace D F I) ↔ ∀ j ∈ S, Q.col j ⬝ᵥ v = 0 := by
    constructor
    · intro hv j hj
      rw [dotProduct_comm]
      exact hv _ ⟨_,hker j hj,rfl⟩
    rintro hv _ ⟨y,hy,rfl⟩
    have he : rows D F *ᵥ y = Q *ᵥ (realMat B *ᵥ y) := by
      simp [Q,mulVec_mulVec,Matrix.mul_assoc,hinv]
    rw [mulVecLin_apply,he,dotProduct_mulVec]
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · have hz : (v ᵥ* Q) j = 0 := (dotProduct_comm _ _).trans (hv j hj)
      rw [hz,zero_mul]
    · have hz : (realMat B *ᵥ y) j = 0 := mem_kernel.mp hy _ (by simpa [S] using hj : f j ∈ I)
      rw [hz,mul_zero]
  obtain ⟨a,ha⟩ := exists_coord hq.1.elementary.ne
  have ha' : realVec q a = 1 := by
    rcases binary h hq a with hz|hz
    · simp [hz] at ha
    simp [hz]
  have hu : Injective f := injective_of_det (show orderedDet D f ≠ 0 from hf.ne_zero)
  have he (l) (hl : l ∈ I) : (realMat D *ᵥ x) l = (realMat D *ᵥ realVec (P.col k)) l := by
    obtain ⟨t,rfl⟩ := hs l hl
    rw [hx _ hl,hrow]
    simp [← hk,hu.eq_iff]
  rw [same hq he]
  exact border Q hb S hint ho _ hq.1.elementary a ha' k

end Projection
end GroupOptimization.TrimodularIP.Sites
