import GroupOptimization.Circuits.Frames

/-!
# A row basis adapted to a circuit line

For one point i of an elementary support, the zero rows together with
i already separate all points of the column space. Thus the ordinary
full-rank minor theorem gives a basis in which the elementary vector
has exactly one nonzero coordinate. No basis exchange search is needed.
-/

namespace GroupOptimization.Circuits

open Function Matrix

variable {ι : Type} {r : ℕ} {A : Matrix ι (Fin r) ℤ}
variable {U : Submodule ℝ (ι → ℝ)} {x y : ι → ℝ}

theorem Elementary.separates (hx : Elementary U x) {i : ι} (hi : x i ≠ 0)
    (hy : y ∈ U) (hz : ∀ j, (x j = 0 ∨ j = i) → y j = 0) : y = 0 := by
  by_contra hn
  have hs : support y ⊆ support x := fun j hj he ↦ hj (hz j (.inl he))
  have he := hx.minimal y hy hn hs
  have hyi : i ∈ support y := he.symm ▸ (show i ∈ support x from hi)
  exact hyi (hz i (.inr rfl))

/-- Agreement on basis rows is agreement throughout the entire column space. -/
theorem rows_ext {f : Fin r → ι} (hf : orderedDet A f ≠ 0)
    (hx : x ∈ columns A) (hy : y ∈ columns A) (he : ∀ j, x (f j) = y (f j)) : x = y := by
  have hn : ((realMat A).submatrix f id).det ≠ 0 := by
    rw [← cast_orderedDet]
    exact_mod_cast hf
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact congrArg (realMat A).mulVecLin (mulVec_injective_of_det_ne_zero hn (funext he))

/-- Fixing any nonzero coordinate, we can request that particular row in the basis. -/
theorem adapted [Fintype ι] (ha : Full A) (hx : Elementary (columns A) x)
    {i : ι} (hi : x i ≠ 0) :
    ∃ (f : Fin r → ι) (j : Fin r), orderedDet A f ≠ 0 ∧ f j = i ∧
      ∀ k, k ≠ j → x (f k) = 0 := by
  classical
  let S := {k | x k = 0 ∨ k = i}
  let R := (realMat A).submatrix (Subtype.val : S → ι) id
  have hR : Injective R.mulVec := by
    intro u v he
    apply (mulVec_injective_iff.mpr ha)
    apply sub_eq_zero.mp
    apply hx.separates hi ((columns A).sub_mem ⟨u, rfl⟩ ⟨v, rfl⟩)
    intro j hj
    exact sub_eq_zero.mpr (congrFun he (⟨j,hj⟩ : S))
  obtain ⟨e, he⟩ := (BinaryMatroids.independent_iff_square R).mp (mulVec_injective_iff.mp hR)
  let f := Subtype.val ∘ e
  have hf : orderedDet A f ≠ 0 := by
    intro hz
    apply he
    change ((realMat A).submatrix f id).det = 0
    rw [← cast_orderedDet, hz, Int.cast_zero]
  have exists_j : ∃ j, f j = i := by
    by_contra! h
    apply hx.ne
    apply rows_ext hf hx.mem (Submodule.zero_mem _)
    intro j
    exact (e j).property.resolve_right (h j)
  obtain ⟨j, hj⟩ := exists_j
  refine ⟨f, j, hf, hj, fun k hk ↦ ?_⟩
  exact (e k).property.resolve_right fun e' ↦ hk (injective_of_det hf (e'.trans hj.symm))

/-- The column of the adjugate lifts all one-row replacement minors at once. -/
def cofactor (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) (j : Fin r) : Fin r → ℤ :=
  (A.submatrix f id).adjugate.col j

theorem cofactor_image (A : Matrix ι (Fin r) ℤ)
    (f : Fin r → ι) (j : Fin r) (k : ι) :
    (A *ᵥ cofactor A f j) k = orderedDet A (update f j k) := by
  let B := A.submatrix f id
  have hu : A.submatrix (update f j k) id = B.updateRow j (A k) := by
    ext a b
    by_cases h : a = j <;> simp [B, h]
  rw [orderedDet, hu, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [mulVec, dotProduct, cofactor, B, mul_comm]

theorem cofactor_pivot (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) (j k : Fin r) :
    (A *ᵥ cofactor A f j) (f k) = if k = j then orderedDet A f else 0 := by
  let B := A.submatrix f id
  change (B * B.adjugate) k j = _
  rw [mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

end GroupOptimization.Circuits
