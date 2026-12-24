import TrimodularIP.Sites.UnitMinimum

/-! # Joint columns in a position basis (§6.1) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {u : τ → Fin n → ℝ}

omit [Fintype ι] in
theorem position_apply : position D i x = (realMat D *ᵥ x) i := rfl

/-- A common set of zero rows and one pivot per column separate all vectors.
The orientations here normalize the pivots to +1. -/
def Joint (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) : Prop :=
  ∃ p : τ → ι, (∀ j k, position D (p j) (u k) = if j = k then 1 else 0) ∧
    ∀ y, (∀ i, (∀ k, position D i (u k) = 0) → position D i y = 0) →
      (∀ j, position D (p j) y = 0) → y = 0

theorem Joint.basis (h : MassRows D F γ) (hu : Joint D u) :
    ∃ (f : Fin n → ι) (j : τ → Fin n), IsUnit (D.submatrix f id).det ∧
      ∀ k, ((realMat D).submatrix f id) *ᵥ u k = Pi.single (j k) 1 := by
  obtain ⟨p,hp,hs⟩ := hu
  let A := {i | ∀ k, position D i (u k) = 0} ∪ Set.range p
  let R := (realMat D).submatrix (Subtype.val : A → ι) id
  have hinj : Injective R.mulVec := by
    intro x y he
    have hz (i : ι) (hi : i ∈ A) : position D i (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun he (⟨i,hi⟩ : A))
    exact sub_eq_zero.mp (hs _ (fun i hi ↦ hz i (.inl hi)) (fun k ↦ hz _ (.inr ⟨k,rfl⟩)))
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
  have hz (k : τ) (l : Fin n) (hne : f l ≠ p k) : position D (f l) (u k) = 0 := by
    rcases (show f l ∈ A from (e l).property) with h|⟨t,ht⟩
    · exact h k
    rw [← ht,hp,ite_eq_right (show t ≠ k by rintro rfl; exact hne ht.symm)]
  have ex (k : τ) : ∃ j, f j = p k := by
    by_contra! hn
    have heq : u k = 0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero (show ((realMat D).submatrix f id).det ≠ 0 by
        rw [← cast_orderedDet]; exact_mod_cast hf)
      rw [mulVec_zero]
      exact funext fun l ↦ hz k l (hn l)
    simpa [heq] using hp k k
  choose j hj using ex
  refine ⟨f,j,hu,fun k ↦ ?_⟩
  ext l
  change position D (f l) (u k) = _
  rw [Pi.single_apply]
  by_cases hl : l = j k
  · simp [hl,hj,hp]
  rw [ite_eq_right hl]
  exact hz k l (fun h ↦ hl (injective_of_det hf (h.trans (hj k).symm)))

theorem Joint.inverse (h : MassRows D F γ) (hu : Joint D u) :
    ∃ (f : Fin n → ι) (j : τ → Fin n), IsUnit (D.submatrix f id).det ∧
      ∀ k, u k = (realMat (D.submatrix f id)⁻¹).col (j k) := by
  obtain ⟨f,j,hf,hp⟩ := hu.basis h
  let B := D.submatrix f id
  refine ⟨f,j,hf,fun k ↦ ?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero (show ((realMat D).submatrix f id).det ≠ 0 by
    rw [← cast_orderedDet]; exact_mod_cast (show orderedDet D f ≠ 0 from hf.ne_zero))
  rw [hp]
  ext i
  change (Pi.single (j k) 1 : Fin n → ℝ) i = (realMat B * realMat B⁻¹) i (j k)
  rw [← realMat_product, mul_nonsing_inv _ hf]
  simp [realMat,Matrix.one_apply,Pi.single_apply]

theorem Joint.minor (h : MassRows D F γ) (hu : Joint D u)
    {s : ℕ} (w : Fin s → ι ⊕ κ) (g : Fin s → τ) :
    |(Matrix.of fun i j ↦ (stacked D F *ᵥ u (g j)) (w i)).det| ≤ 1 := by
  obtain ⟨f,j,hf,hp⟩ := hu.inverse h
  let B := D.submatrix f id
  have hB : SignedRows (stacked D F) (realMat B) :=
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
  simp only [hp]
  exact hb' s w (j ∘ g)

end GroupOptimization.TrimodularIP.Linkage
