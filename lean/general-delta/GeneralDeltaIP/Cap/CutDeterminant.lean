import GeneralDeltaIP.Cap.CutList

/-!
# Factorization of the minors selected by a cut

Lift a basis of the projection and a basis of the section to the original
space. In these rational coordinates every selected minor has block triangular
form. Eliminating the determinant of the change of basis gives a proportionality
identity over the natural numbers, without choosing a denominator.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary

variable {ι : Type} {r p q : ℕ} {S : Set ι}
variable {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

/-- Lift projection rows freely and section rows by zero extension. -/
private theorem cut_lift (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r) :
    ∃ T : Matrix (Fin r) ι ℚ, (∀ i, T.row i ∈ L) ∧
      ∀ (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S),
        (T.submatrix id (cutList e I J)).det =
          ((B.submatrix id I).det : ℚ) * (C.submatrix id J).det := by
  have hb (i : Fin p) : (B.map (Int.castRingHom ℚ)).row i ∈ project L Sᶜ :=
    hB.2 ▸ (show (B.map (Int.castRingHom ℚ)).row i ∈ rowSpace B from
      Submodule.subset_span ⟨i, rfl⟩)
  have hc (i : Fin q) : (C.map (Int.castRingHom ℚ)).row i ∈ sectionSpace L S :=
    hC.2 ▸ (show (C.map (Int.castRingHom ℚ)).row i ∈ rowSpace C from
      Submodule.subset_span ⟨i, rfl⟩)
  choose v hv hv' using fun i ↦ mem_project.mp (hb i)
  choose w hw hw₀ hw' using fun i ↦ mem_sectionSpace.mp (hc i)
  let T : Matrix (Fin r) ι ℚ := of (Sum.elim v w ∘ e.symm)
  have hleft (i : Fin p) : T.row (e (.inl i)) = v i := by
    change Sum.elim v w (e.symm (e (.inl i))) = _
    simp
  have hright (i : Fin q) : T.row (e (.inr i)) = w i := by
    change Sum.elim v w (e.symm (e (.inr i))) = _
    simp
  refine ⟨T, ?_, ?_⟩
  · intro i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · exact hleft i ▸ hv i
    · exact hright i ▸ hw i
  intro I J
  let V : Matrix (Fin p) (Fin q) ℚ := of fun i j ↦ v i (J j)
  have block : (T.submatrix id (cutList e I J)).submatrix e e =
      fromBlocks ((B.submatrix id I).map (Int.castRingHom ℚ)) V 0
        ((C.submatrix id J).map (Int.castRingHom ℚ)) := by
    ext (i | i) (j | j) <;>
      simp only [submatrix_apply, id_eq, cutList_inl, cutList_inr]
    · exact (congrFun (hleft i) _).trans (congrFun (hv' i) (I j))
    · exact congrFun (hleft i) _
    · exact (congrFun (hright i) _).trans (congrFun (hw₀ i) (I j))
    · exact (congrFun (hright i) _).trans (congrFun (hw' i) (J j))
  rw [← det_submatrix_equiv_self e, block, det_fromBlocks_zero₂₁, Int.cast_det,
    Int.cast_det]
  rfl

/-- A common rational scalar multiplies every cut minor to give the
corresponding product of the projection and section determinants. -/
theorem Presents.cut_det (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r) :
    ∃ t : ℚ, ∀ (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S),
      t * (A.submatrix id (cutList e I J)).det =
        ((B.submatrix id I).det : ℚ) * (C.submatrix id J).det := by
  obtain ⟨T, ht, hdet⟩ := cut_lift hB hC e
  rw [← hA.2, rowSpace_eq_range] at ht
  choose v hv using fun i ↦ LinearMap.mem_range.mp (ht i)
  let M : Matrix (Fin r) (Fin r) ℚ := of v
  have he : T = M * A.map (Int.castRingHom ℚ) := by
    ext i j
    change T.row i j = _
    rw [← hv i, mulVecLin_apply, mulVec_transpose]
    rfl
  refine ⟨M.det, fun I J ↦ ?_⟩
  rw [← hdet, he, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
    det_mul, Int.cast_det]
  rfl

variable [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

theorem Presents.cut_scale (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ I J,
      a * magnitude A (cutList e I J) = b * (magnitude B I * magnitude C J) := by
  obtain ⟨t, ht⟩ := hA.cut_det hB hC e
  obtain ⟨I₀, hi⟩ := hB.exists_ne_zero
  obtain ⟨J₀, hj⟩ := hC.exists_ne_zero
  have hk : (A.submatrix id (cutList e I₀ J₀)).det ≠ 0 := by
    intro hz
    have hz' := ht I₀ J₀
    rw [hz, Int.cast_zero, mul_zero] at hz'
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hi))
      (Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hj)) hz'.symm
  refine ⟨magnitude B I₀ * magnitude C J₀, magnitude A (cutList e I₀ J₀),
    Nat.pos_of_ne_zero (mul_ne_zero hi hj), Int.natAbs_pos.mpr hk, fun I J ↦ ?_⟩
  have cross : ((B.submatrix id I₀).det * (C.submatrix id J₀).det) *
      (A.submatrix id (cutList e I J)).det = (A.submatrix id (cutList e I₀ J₀)).det *
      ((B.submatrix id I).det * (C.submatrix id J).det) := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, ← ht]
    rw [mul_assoc, mul_left_comm]
  simpa only [magnitude, Int.natAbs_mul] using congrArg Int.natAbs cross

end GroupOptimization.GeneralDeltaIP.Cap
