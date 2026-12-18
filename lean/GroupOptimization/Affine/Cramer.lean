import GroupOptimization.Affine.Basic

/-!
# A two-column Cramer identity

Paper II, Lemma 15.3. The determinant divides the two by two minors
of a pair of Cramer vectors. This version of the Plücker relation
uses a single column replacement, so it also holds at a singular matrix.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (M : Matrix ι ι ℤ) (f g : ι → ℤ)

private theorem replaced_column (i : ι) (w : ι → ℤ) :
    M *ᵥ w = M.updateCol i f *ᵥ w + w i • (M.col i - f) := by
  have e : M = M.updateCol i f + vecMulVec (M.col i - f) (Pi.single i 1) := by
    ext a b
    by_cases h : b = i <;> simp [vecMulVec, h]
  conv_lhs => rw [e, add_mulVec, vecMulVec_mulVec]
  ext a
  simp [mul_comm]

theorem cramer_relation {i j : ι} (hne : j ≠ i) :
    M.det * ((M.updateCol i f).cramer g j) =
      M.cramer f i * M.cramer g j - M.cramer f j * M.cramer g i := by
  let N := M.updateCol i f
  have e : N.cramer g i = M.cramer g i := by
    rw [cramer_apply, cramer_apply, show N = _ from rfl, updateCol_idem]
  have h := replaced_column M f i (N.cramer g)
  change M *ᵥ N.cramer g = N *ᵥ N.cramer g + _ at h
  rw [mulVec_cramer, e] at h
  have he := congrArg M.cramer h
  have hc (x : ι → ℤ) : M.cramer (M *ᵥ x) = M.det • x := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [hc, map_add, map_smul, map_smul, map_sub, cramer_row_self M (M.col i) i (fun _ ↦ rfl)] at he
  have hh := congrFun he j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Pi.single_eq_of_ne hne, show N.det = M.cramer f i from rfl] at hh
  change M.det * N.cramer g j = _
  rw [hh]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem proportional {v w : ι → ℤ} {i : ι} (h : ∀ j, v i * w j = v j * w i) :
    v i • w = w i • v := by
  ext j
  exact (h j).trans (mul_comm _ _)

/-- An independent pair of right sides gives two nonproportional
Cramer columns at any nonsingular matrix. -/
theorem cramer_separates (hm : M.det ≠ 0) {x y : ι}
    (hne : f x * g y ≠ f y * g x) :
    ∃ i j, M.cramer f i * M.cramer g j ≠ M.cramer f j * M.cramer g i := by
  have hf : M.cramer f ≠ 0 := by
    intro hz
    have h := M.mulVec_cramer f
    rw [hz, mulVec_zero] at h
    have h0 := (smul_eq_zero.mp h.symm).resolve_left hm
    exact hne (by simp [h0])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  change M.cramer f i ≠ 0 at hi
  by_contra! h
  have he := congrArg (fun w ↦ M *ᵥ w) (proportional (h i))
  simp only [mulVec_smul, mulVec_cramer] at he
  have eq (k : ι) : M.cramer f i * g k = M.cramer g i * f k := by
    apply mul_left_cancel₀ hm
    have hk := congrFun he k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [mul_left_comm, hk, mul_left_comm]
  apply hne
  apply mul_left_cancel₀ hi
  rw [mul_left_comm, eq, mul_left_comm _ (f y), eq]
  ring

/-- Bounded Cramer columns for independent right sides bound the
original determinant. -/
theorem cramer_bound {x y : ι} (hne : f x * g y ≠ f y * g x)
    {B C : ℕ} (hf : ∀ i, |M.cramer f i| ≤ (B : ℤ))
    (hg : ∀ i, |M.cramer g i| ≤ (C : ℤ)) : |M.det| ≤ 2 * (B : ℤ) * C := by
  by_cases hz : M.det = 0
  · simp [hz]
    positivity
  obtain ⟨i,j,he⟩ := cramer_separates M f g hz hne
  have hji : j ≠ i := by rintro rfl; exact he rfl
  have hd := Int.natAbs_le_of_dvd_ne_zero ⟨_, (cramer_relation M f g hji).symm⟩ (sub_ne_zero.mpr he)
  have hprod (a b : ι) : |M.cramer f a * M.cramer g b| ≤ (B : ℤ) * C := by
    rw [abs_mul]
    exact mul_le_mul (hf _) (hg _) (abs_nonneg _) (by positivity)
  calc
    _ ≤ |M.cramer f i * M.cramer g j - M.cramer f j * M.cramer g i| := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hd)
    _ ≤ _ := (abs_sub _ _).trans (by linarith [hprod i j, hprod j i])

end GroupOptimization.Affine
