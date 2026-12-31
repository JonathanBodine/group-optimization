import GeneralDeltaIP.Cap.Presentation

/-!
# Independence of the normalized coordinates and spectrum

Two lists of minors can agree up to scale with different index types, for
instance for dual spaces. Their gcds have the same scale relation. We first
prove this list comparison and then specialize to rational row operations.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Finset
open GroupConstrainedIP.MinorBounds

variable {ι : Type} {r s : ℕ}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}
variable {L : Submodule ℚ (ι → ℚ)}

/-- Relative determinants are preserved by a rational row change. -/
theorem cross_magnitude {C : Matrix (Fin r) ι ℤ} (h : rowSpace C ≤ rowSpace A)
    (I J : Fin r → ι) :
    magnitude C I * magnitude A J = magnitude A I * magnitude C J := by
  obtain ⟨M, hM⟩ := factor h
  have scale (K : Fin r → ι) : ((C.submatrix id K).det : ℚ) =
      M.det * (A.submatrix id K).det := by
    rw [Int.cast_det, Int.cast_det]
    change ((C.map (Int.castRingHom ℚ)).submatrix id K).det =
      M.det * ((A.map (Int.castRingHom ℚ)).submatrix id K).det
    rw [hM, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul]
  have he : (C.submatrix id I).det * (A.submatrix id J).det =
      (A.submatrix id I).det * (C.submatrix id J).det := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, scale I, scale J, mul_assoc, mul_left_comm]
  simpa only [magnitude, Int.natAbs_mul] using congrArg Int.natAbs he

variable [Fintype ι]

/-- Proportional lists have identical normalized coordinates at matching
indices. Matching nonzero entries in both directions suffices for the gcd. -/
theorem normalized_eq_of_scaled {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : ∀ I, magnitude A I ≠ 0 → ∃ J, a * magnitude A I = b * magnitude B J)
    (g : ∀ J, magnitude B J ≠ 0 → ∃ I, a * magnitude A I = b * magnitude B J)
    {I : Fin r → ι} {J : Fin s → ι} (h : a * magnitude A I = b * magnitude B J) :
    normalized A I = normalized B J := by
  have he : a * content A = b * content B := by
    have hg : univ.gcd (fun i ↦ a * magnitude A i) =
        univ.gcd (fun j ↦ b * magnitude B j) := by
      apply Nat.dvd_antisymm
      · refine (max_content_mono (f := fun j ↦ b * magnitude B j)
          (g := fun i ↦ a * magnitude A i) ?_).2
        intro j hj
        obtain ⟨i, hi⟩ := g j (right_ne_zero_of_mul hj)
        exact ⟨i, hi.symm⟩
      · exact (max_content_mono (f := fun i ↦ a * magnitude A i)
          (g := fun j ↦ b * magnitude B j) fun i hi ↦ f i (right_ne_zero_of_mul hi)).2
    simpa only [content, Finset.gcd_mul_left, normalize_eq] using hg
  unfold normalized
  rw [← Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero ha), h, he,
    Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hb)]

/-- Two integral row bases give equal normalized magnitudes on every list,
including dependent column lists. -/
theorem Presents.normalized_eq {C : Matrix (Fin r) ι ℤ} (hA : Presents A L)
    (hC : Presents C L) (I : Fin r → ι) : normalized A I = normalized C I := by
  obtain ⟨J, hJ⟩ := hA.exists_ne_zero
  obtain ⟨K, hK⟩ := hC.exists_ne_zero
  have cross := cross_magnitude (hC.2.trans hA.2.symm).le J
  have hn : magnitude C J ≠ 0 :=
    left_ne_zero_of_mul ((cross K).symm ▸ mul_ne_zero hJ hK)
  exact normalized_eq_of_scaled hn hJ (fun i _ ↦ ⟨i, cross i⟩)
    (fun i _ ↦ ⟨i, cross i⟩) (cross I)

theorem Presents.matrixSpectrum_eq (hA : Presents A L) (hB : Presents B L) :
    matrixSpectrum A = matrixSpectrum B := by
  have he := hA.dim.symm.trans hB.dim
  subst s
  unfold matrixSpectrum
  simp_rw [hA.normalized_eq hB]

theorem Presents.spectrum_eq (hA : Presents A L) : spectrum L = matrixSpectrum A := by
  ext d
  constructor
  · rintro ⟨s, B, hB, hd⟩
    rwa [hA.matrixSpectrum_eq hB]
  · exact fun hd ↦ ⟨r, A, hA, hd⟩

end GroupOptimization.GeneralDeltaIP.Cap
