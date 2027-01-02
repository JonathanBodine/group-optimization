import TrimodularIP.Algorithm.Lattice

/-! # The residue lattice and the integral change of variables for Lemma 8.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Circuits PrimeBasis
open scoped Classical

variable {ι κ : Type} {n : ℕ}

/-- Every row is integral or is an integral row plus or minus one third of the
same integer row. This includes both signs of the rows in the rounding LP. -/
def ThirdRows (M : Matrix ι κ ℝ) (g : κ → ℤ) : Prop :=
  ∀ i, ∃ (a : κ → ℤ) (s : ℤ), |s| ≤ 1 ∧
    ∀ j, M i j = a j + (s : ℝ) * g j / 3

namespace Sixfold

/-- A basis for the kernel of the residue. Its determinant is three in
the manuscript setting. For a trivial residue the identity suffices. -/
theorem thirdBasis (g : Fin n → ℤ) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, (B.det = 1 ∨ B.det = 3) ∧
      ((∃ i, ¬ (3 : ℤ) ∣ g i) → B.det = 3) ∧
      ∀ x, (∃ y, B *ᵥ y = x) ↔ (3 : ℤ) ∣ g ⬝ᵥ x := by
  by_cases hn : ∃ i, ¬ (3 : ℤ) ∣ g i
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨h,hh,_,he⟩ := normalize (Or.inr rfl : (3 : ℤ) = 2 ∨ (3 : ℤ) = 3) hi
    exact ⟨W 3 h i,Or.inr (det_W hh),fun _ ↦ det_W hh,
      fun x ↦ (image_W hh x).trans (he x)⟩
  refine ⟨1,Or.inl det_one,fun h ↦ (hn h).elim,fun x ↦ ?_⟩
  push Not at hn
  exact ⟨fun _ ↦ dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hn i) (x i),
    fun _ ↦ ⟨x,one_mulVec _⟩⟩

variable {M : Matrix ι (Fin n) ℝ} {g : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) ℤ} {Q : Matrix ι (Fin n) ℤ}

/-- Every signed row takes integral values on the residue lattice. -/
theorem thirdReading (hg : ThirdRows M g) {x : Fin n → ℤ}
    (hx : (3 : ℤ) ∣ g ⬝ᵥ x) (i : ι) : ∃ z : ℤ, (M *ᵥ realVec x) i = z := by
  obtain ⟨a,s,_,ha⟩ := hg i
  obtain ⟨k,hk⟩ := hx
  have he : M i = realVec a + ((s : ℝ) / 3) • realVec g := by
    ext j
    rw [ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realVec_apply,realVec_apply]
    ring
  refine ⟨a ⬝ᵥ x + s * k,?_⟩
  rw [mulVec,he,add_dotProduct,smul_dotProduct,← cast_dot_chart,← cast_dot_chart,hk]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- In the lattice basis all entries of the stacked matrix are integral. -/
theorem thirdMatrix (hg : ThirdRows M g) (hk : ∀ x, (3 : ℤ) ∣ g ⬝ᵥ (B *ᵥ x)) :
    ∃ Q : Matrix ι (Fin n) ℤ, realMat Q = M * realMat B := by
  have h (i : ι) (j : Fin n) : ∃ z : ℤ, (M * realMat B) i j = z := by
    have e := thirdReading hg (hk (Pi.single j 1)) i
    rw [mulVec_single_one] at e
    exact e
  choose q hq using h
  exact ⟨of q,by ext i j; exact (hq i j).symm⟩

/-- The same change multiplies each ordered maximal minor by the determinant
of the basis, hence by at most three. -/
theorem thirdMinor (hQ : realMat Q = M * realMat B) (hd : B.det = 1 ∨ B.det = 3)
    (f : Fin n → ι) (hm : |(M.submatrix f id).det| ≤ 1) :
    |(Q.submatrix f id).det| ≤ 3 := by
  have he : realMat (Q.submatrix f id) = M.submatrix f id * realMat B := by
    change (realMat Q).submatrix f id = _
    rw [hQ,submatrix_mul _ _ f id id Function.bijective_id]
    rfl
  suffices |(realMat (Q.submatrix f id)).det| ≤ (3 : ℝ) by
    rw [realMat_det] at this
    exact_mod_cast this
  rw [he,det_mul,abs_mul,realMat_det]
  rcases hd with h|h <;> rw [h] <;> norm_num <;> linarith

end Sixfold
end GroupOptimization.TrimodularIP
