import TrimodularIP.Rounding.IntegralOptimum

/-! # The signed multiplier LP of Lemma 8.3 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Deletion

open Matrix Finset Circuits Representatives
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The positive variables run over all rows and the negative ones only over old rows. -/
def signedMatrix (D : Matrix ι κ ℤ) (old : Finset ι) : Matrix κ (ι ⊕ old) ℤ :=
  (D.fromRows (-(D.submatrix (fun i : old ↦ i.val) id)))ᵀ

omit [Fintype ι] [Fintype κ] in
theorem signedMatrix_tu {D : Matrix ι κ ℤ} (htu : D.IsTotallyUnimodular)
    (old : Finset ι) : (signedMatrix D old).IsTotallyUnimodular := by
  let p : ι ⊕ old → ι := Sum.elim id Subtype.val
  let s : ι ⊕ old → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hs (i) : |s i| = 1 := by cases i <;> simp [s]
  unfold signedMatrix
  apply IsTotallyUnimodular.transpose
  intro n I J hI hJ
  have he : (signedMatrix D old)ᵀ.submatrix I J =
      diagonal (s ∘ I) * (D.submatrix p id).submatrix I J := by
    ext i j
    rw [diagonal_mul]
    simp only [signedMatrix, transpose_transpose, submatrix_apply, Function.comp_apply]
    cases I i <;> simp [p,s]
  apply (Polyhedra.sign_iff_abs_le _).mpr
  change |((signedMatrix D old)ᵀ.submatrix I J).det| ≤ 1
  rw [he,det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp only [Function.comp_apply, hs, prod_const_one, one_mul]
  exact (Polyhedra.sign_iff_abs_le _).mp ((htu.submatrix p id) n I J hI hJ)

theorem signedMatrix_eval (D : Matrix ι κ ℤ) (old : Finset ι) (z : ι ⊕ old → ℝ)
    (x : κ → ℝ) :
    (realMat (signedMatrix D old) *ᵥ z) ⬝ᵥ x =
      (z ∘ Sum.inl) ⬝ᵥ (realMat D *ᵥ x) -
        (z ∘ Sum.inr) ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val) := by
  have he : realMat (signedMatrix D old) =
      ((realMat D).fromRows (-((realMat D).submatrix (fun i : old ↦ i.val) id)))ᵀ := by
    ext i j
    cases j <;> simp [realMat, signedMatrix]
  rw [he, mulVec_transpose, vecMul_fromRows, add_dotProduct, ← dotProduct_mulVec,
    ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
  rfl

/-- Integral signed multipliers of minimum cost among all real feasible pairs. -/
theorem signedMultipliers {D : Matrix ι κ ℤ} (htu : D.IsTotallyUnimodular)
    (old : Finset ι) (φ : κ → ℤ) (Y : old → ℝ) (hy : 0 ≤ Y)
    (u : ι → ℝ) (β : old → ℝ) (hu : 0 ≤ u) (hb : 0 ≤ β)
    (he : ∀ x, u ⬝ᵥ (realMat D *ᵥ x) = realVec φ ⬝ᵥ x +
      β ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val)) :
    ∃ (a : ι → ℤ) (b : old → ℤ), 0 ≤ a ∧ 0 ≤ b ∧
      (∀ x, realVec a ⬝ᵥ (realMat D *ᵥ x) -
        realVec b ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val) = realVec φ ⬝ᵥ x) ∧
      ∀ (p : ι → ℝ) (q : old → ℝ), 0 ≤ p → 0 ≤ q →
        (∀ x, p ⬝ᵥ (realMat D *ᵥ x) = realVec φ ⬝ᵥ x +
          q ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val)) → realVec b ⬝ᵥ Y ≤ q ⬝ᵥ Y := by
  let f : (ι ⊕ old → ℝ) →ₗ[ℝ] ℝ := (row Y).comp (LinearMap.funLeft ℝ ℝ Sum.inr)
  have feasible (p : ι → ℝ) (q : old → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (h : ∀ x, p ⬝ᵥ (realMat D *ᵥ x) = realVec φ ⬝ᵥ x +
        q ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val)) :
      0 ≤ Sum.elim p q ∧ realMat (signedMatrix D old) *ᵥ Sum.elim p q = realVec φ := by
    constructor
    · rintro (i | i)
      · exact hp i
      · exact hq i
    apply dotProduct_eq _ _
    intro x
    rw [signedMatrix_eval]
    exact sub_eq_iff_eq_add.mpr (h x)
  obtain ⟨z,hz,heq,hmin,_⟩ := integral_optimum (signedMatrix_tu htu old) φ f
    ⟨_,feasible u β hu hb he⟩ ⟨0,fun x hx _ ↦
      dotProduct_nonneg_of_nonneg hy (show 0 ≤ x ∘ Sum.inr from fun i ↦ hx (.inr i))⟩
  refine ⟨z ∘ Sum.inl,z ∘ Sum.inr,fun i ↦ hz (.inl i),fun i ↦ hz (.inr i),?_,?_⟩
  · intro x
    rw [← heq, signedMatrix_eval]
    rfl
  intro p q hp hq h
  obtain ⟨hn,hh⟩ := feasible p q hp hq h
  rw [dotProduct_comm, dotProduct_comm q]
  exact hmin _ hn hh

end GroupOptimization.TrimodularIP.Deletion
