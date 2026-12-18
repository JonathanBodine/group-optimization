import GroupOptimization.IP.Scan

/-!
# An integral image presentation computed by a TU pivot scan

Paper II, Corollary 10.4. At the end of elimination the upper right block J
is TU and cuts out the image of T. The negative D of the lower right block
is an explicit lifting matrix. No row-basis oracle or rank test is used.
-/

namespace GroupOptimization.IP.Elimination

open Polyhedra Matrix

variable {p n : ℕ} {T : Mat ℤ p n} {M : Tableau p n}

/-- The two right blocks retain the identity contribution of the initial rows. -/
private def Frame (T : Mat ℤ p n) (M : Tableau p n) : Prop :=
  ∀ i j, M (.inl i) (.inr j) =
    (1 : Mat ℤ p p) i j + ∑ u, T i u * M (.inr u) (.inr j)

private theorem Frame.advance (f : Frame T M) (h : Good T M) (r : Fin p) :
    Frame T (advance M r) := by
  unfold Elimination.advance
  split
  · exact f
  next c _ =>
    intro i j
    simp only [reduce, erase, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [f i j, h.cols i c]
    ring

private theorem Frame.scan (f : Frame T M) (h : Good T M) (rs : List (Fin p)) :
    Frame T (rs.foldl Elimination.advance M) := by
  induction rs generalizing M with
  | nil => exact f
  | cons r rs ih => exact ih (f.advance h r) (h.advance r)

/-- TU equations on readings, including redundant zero rows. -/
def presentation (T : Mat ℤ p n) : Mat ℤ p p :=
  (finish T).submatrix Sum.inl Sum.inr

/-- Recovery of variables from their readings. -/
def decode (T : Mat ℤ p n) : Mat ℤ n p := -shift T

theorem presentation_tu (h : TotallyUnimodular T) :
    TotallyUnimodular (presentation T) := (good_finish h).tu.submatrix _ _

theorem presentation_eq (h : TotallyUnimodular T) :
    presentation T = 1 + T * shift T := by
  have h0 : Frame T (start T) := by
    intro i j
    simp [start]
  ext i j
  exact h0.scan (good_start h) (List.finRange p) i j

theorem presentation_mul (h : TotallyUnimodular T) :
    presentation T * T = 0 := by
  rw [presentation_eq h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  simpa only [proj_eq h, Matrix.mul_add, Matrix.mul_one] using mul_proj h

theorem present (h : TotallyUnimodular T) (x : Vec ℤ n) :
    presentation T *ᵥ T *ᵥ x = 0 := by
  rw [mulVec_mulVec, presentation_mul h, zero_mulVec]

theorem encode_decode (h : TotallyUnimodular T) {y : Vec ℤ p}
    (hy : presentation T *ᵥ y = 0) : T *ᵥ decode T *ᵥ y = y := by
  rw [presentation_eq h, add_mulVec, one_mulVec, ← mulVec_mulVec] at hy
  rw [decode, neg_mulVec, mulVec_neg]
  exact (eq_neg_of_add_eq_zero_left hy).symm

/-- Rational full column rank suffices for uniqueness of integral lifts. -/
theorem full_injective (hr : (T.map (Int.castRingHom ℚ)).rank = n) :
    Function.Injective T.mulVec := by
  have hi : Function.Injective (T.map (Int.castRingHom ℚ)).mulVec := by
    rw [mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, Fintype.card_fin]
    exact hr.symm
  intro x y he
  have hxy : intVec ℚ x = intVec ℚ y := by
    apply hi
    ext i
    exact ((Int.castRingHom ℚ).map_mulVec T x i).symm.trans <|
      (congrArg (fun v ↦ (Int.castRingHom ℚ) (v i)) he).trans
        ((Int.castRingHom ℚ).map_mulVec T y i)
  simpa only [intVec, funext_iff, Int.cast_inj] using hxy

theorem decode_encode (h : TotallyUnimodular T)
    (hr : (T.map (Int.castRingHom ℚ)).rank = n) (x : Vec ℤ n) :
    decode T *ᵥ T *ᵥ x = x :=
  full_injective hr (encode_decode h (present h x))

end GroupOptimization.IP.Elimination
