import GroupOptimization.GroupConstrainedIP.Lemmas.FractionalMinors

/-!
# Determinants in basis coordinates

Completing a minor by identity rows identifies each scaled determinant
with a signed maximal minor of the original integer matrix.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Affine
open Matrix Polyhedra IP

variable {p n k : ℕ} {A : Mat ℤ p n} {I : Fin n → Fin p} {d a : ℤ}

/-- Complete a minor by inserting all complementary identity rows, with
row and column indices permuted simultaneously to preserve its sign.
The chosen rows may repeat, which also covers vanishing minors. -/
theorem complete_minor {R : Type} [CommRing R] {T : Mat R p n}
    (hI : T.submatrix I id = 1) (f : Fin k → Fin p) (g : Fin k → Fin n)
    (hg : Function.Injective g) :
    ∃ J : Fin n → Fin p, (T.submatrix J id).det = (T.submatrix f g).det := by
  classical
  let C := (Set.range g)ᶜ
  let e : Fin k ⊕ C ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range g))
  let pick : Fin k ⊕ C → Fin p := Sum.elim f fun i ↦ I i
  let J := pick ∘ e.symm
  have sel (i) : J (e i) = pick i := by simp [J]
  have row (i j) : T (I i) j = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun hI i) j
  have block : (T.submatrix J id).submatrix e e =
      fromBlocks (T.submatrix f g) (T.submatrix f (Subtype.val : C → Fin n))
        0 (1 : Matrix C C R) := by
    ext (i | i) (j | j) <;> rw [submatrix_apply, submatrix_apply, sel]
    · rfl
    · rfl
    · change T (I i.val) (g j) = 0
      rw [row, ite_eq_right]
      exact fun h ↦ i.property ⟨j, h.symm⟩
    · change T (I i.val) j.val = (1 : Matrix C C R) i j
      rw [row, Matrix.one_apply]
      by_cases h : i = j
      · subst j; simp
      · rw [ite_eq_right (fun he ↦ h (Subtype.ext he)), ite_eq_right h]
  refine ⟨J, ?_⟩
  rw [← det_submatrix_equiv_self e, block, det_fromBlocks_zero₂₁, det_one, mul_one]

def numerator (A : Mat ℤ p n) (I : Fin n → Fin p) :=
  let B := A.submatrix I id
  A * (B.det.sign • B.adjugate)

def normalized (A : Mat ℤ p n) (I : Fin n → Fin p) :=
  overQ A * (overQ (A.submatrix I id))⁻¹

theorem basisUnit (hd : d ≠ 0) (hb : |(A.submatrix I id).det| = d) :
    IsUnit (overQ (A.submatrix I id)).det := by
  rw [isUnit_iff_ne_zero]
  change ((A.submatrix I id).map fun x ↦ (x : ℚ)).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast (abs_ne_zero.mp (hb.symm ▸ hd))

theorem numerator_cast (hd : d ≠ 0) (hb : |(A.submatrix I id).det| = d) :
    overQ (numerator A I) = (d : ℚ) • normalized A I := by
  let B := A.submatrix I id
  have he : numerator A I * B = d • A := by
    change A * (B.det.sign • B.adjugate) * B = _
    rw [Matrix.mul_assoc, Matrix.smul_mul, adjugate_mul, smul_smul, Int.sign_mul_self,
      Int.natCast_natAbs, show |B.det| = d from hb, Matrix.mul_smul, Matrix.mul_one]
  have hh : overQ (numerator A I) * overQ B = (d : ℚ) • overQ A := by
    ext i j
    have h := congrFun (congrFun he i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, overQ,
      Matrix.map_apply, Int.coe_castRingHom] at h ⊢
    exact_mod_cast h
  have ht := congrArg (fun M : Mat ℚ p n ↦ M * (overQ B)⁻¹) hh
  rw [Matrix.mul_assoc, mul_nonsing_inv _ (basisUnit hd hb), Matrix.mul_one, Matrix.smul_mul] at ht
  exact ht

theorem entry_minor (i : Fin p) (j : Fin n) :
    numerator A I i j = (A.submatrix I id).det.sign *
      (A.submatrix (Function.update I j i) id).det := by
  let B := A.submatrix I id
  have hrow : A.submatrix (Function.update I j i) id = B.updateRow j (A i) := by
    ext a b
    by_cases h : a = j <;> simp [B, h]
  change (A * (B.det.sign • B.adjugate)) i j = _
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hrow,
    ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose]
  rfl

theorem numerator_scaled (hd : d ≠ 0) (hb : |(A.submatrix I id).det| = d)
    (ha : ∀ J : Fin n → Fin p, InMinorSet a (A.submatrix J id).det) :
    Scaled a d (numerator A I) := by
  have hn := basisUnit hd hb
  have hi : (normalized A I).submatrix I id = 1 := by
    unfold normalized
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
    exact mul_nonsing_inv _ hn
  have hm : normalized A I * overQ (A.submatrix I id) = overQ A := by
    rw [normalized, Matrix.mul_assoc, nonsing_inv_mul _ hn, Matrix.mul_one]
  intro k f g
  by_cases hg : Function.Injective g
  · obtain ⟨J,hJ⟩ := complete_minor hi f g hg
    have he : ((normalized A I).submatrix J id).det * (overQ (A.submatrix I id)).det =
        (overQ (A.submatrix J id)).det := by
      change _ = ((overQ A).submatrix J id).det
      conv_rhs => rw [← hm]
      rw [← det_mul, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    have he' : |(d : ℚ) * ((normalized A I).submatrix f g).det| =
        |((A.submatrix J id).det : ℚ)| := by
      have hdet (K : Fin n → Fin p) : (overQ (A.submatrix K id)).det =
          ((A.submatrix K id).det : ℚ) := (Int.cast_det _).symm
      have hd' : (d : ℚ) = |(overQ (A.submatrix I id)).det| := by
        rw [hdet, ← hb, Int.cast_abs]
      rw [← hJ, hd', abs_mul, abs_abs, mul_comm, ← abs_mul, he, hdet]
    obtain ⟨x,hx,hx'⟩ : ∃ x, Allowed a x ∧
        (d : ℚ) * ((normalized A I).submatrix f g).det = (x : ℚ) := by
      rcases abs_eq_abs.mp he' with he' | he'
      · exact ⟨_,ha J,he'⟩
      · exact ⟨_,(allowed_neg (a := a) (x := (A.submatrix J id).det)).mpr (ha J),
          by rw [Int.cast_neg]; exact he'⟩
    refine ⟨x,hx,?_⟩
    have hv : (((numerator A I).submatrix f g).det : ℚ) =
        (d : ℚ)^k * ((normalized A I).submatrix f g).det := by
      rw [Int.cast_det, ← submatrix_map]
      change ((overQ (numerator A I)).submatrix f g).det = _
      rw [numerator_cast hd hb]
      change ((d : ℚ) • (normalized A I).submatrix f g).det = _
      rw [det_smul, Fintype.card_fin]
    rw [← Int.cast_inj (α := ℚ), Int.cast_mul, Int.cast_mul, Int.cast_pow,
      hv, mul_left_comm, hx']
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hg
  exact ⟨0,Or.inl rfl,by rw [det_zero_of_column_eq hne (fun z ↦ by simp [hxy]),mul_zero,mul_zero]⟩

end GroupOptimization.GroupConstrainedIP.Affine
