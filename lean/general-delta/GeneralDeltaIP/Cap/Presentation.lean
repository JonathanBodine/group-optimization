import GeneralDeltaChallenges.Cap
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-!
# Integral presentations of rational subspaces

Clear denominators in a rational basis. The nonsingular-minor criterion from
Paper II applies over ℚ, and gives positive content in every dimension.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Finset Module Submodule
open GroupConstrainedIP.MinorBounds

variable {ι : Type} {r s : ℕ} {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

/-- Every integral presentation has exactly the rational dimension many rows. -/
theorem Presents.dim (h : Presents A L) : finrank ℚ L = r := by
  rw [← h.2, rowSpace, finrank_span_eq_card h.1, Fintype.card_fin]

theorem rowSpace_eq_range (A : Matrix (Fin r) ι ℤ) :
    rowSpace A = LinearMap.range (A.map (Int.castRingHom ℚ))ᵀ.mulVecLin := by
  rw [range_mulVecLin, col_transpose, rowSpace]

/-- Rational change of coordinates. Each row of `B` admits coefficients in `A`. -/
theorem factor {B : Matrix (Fin s) ι ℤ} (h : rowSpace B ≤ rowSpace A) :
    ∃ C : Matrix (Fin s) (Fin r) ℚ,
      B.map (Int.castRingHom ℚ) = C * A.map (Int.castRingHom ℚ) := by
  have ex (i : Fin s) : ∃ v, (A.map (Int.castRingHom ℚ))ᵀ *ᵥ v =
      (B.map (Int.castRingHom ℚ)).row i := by
    rw [rowSpace_eq_range A] at h
    exact h (show (B.map (Int.castRingHom ℚ)).row i ∈ rowSpace B from subset_span ⟨i, rfl⟩)
  choose v hv using ex
  refine ⟨of v, ?_⟩
  ext i j
  change (B.map (Int.castRingHom ℚ)).row i j = _
  rw [← hv i, mulVec_transpose]
  rfl

/-- Reading a row minor on the transpose gives exactly Paper II's magnitude. -/
theorem magnitude_eq_magn (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    magnitude A I = magn Aᵀ I := by
  rw [magnitude, magn, orderedDet, ← transpose_submatrix, det_transpose]

variable [Fintype ι]

/-- Clearing one common denominator preserves the rational basis, including
when the space or the label set is empty. -/
theorem exists_presentation (L : Submodule ℚ (ι → ℚ)) :
    ∃ A : Matrix (Fin (finrank ℚ L)) ι ℤ, Presents A L := by
  let b := finBasis ℚ L
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ L) × ι ↦ (b p.1).val p.2)
  have hne : (d.val : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  let c := b.unitsSMul (fun _ ↦ Units.mk0 _ hne)
  have ex (i : Fin (finrank ℚ L)) (j : ι) : ∃ z : ℤ, (z : ℚ) = (c i).val j := by
    obtain ⟨z, hz⟩ := hd (i, j)
    refine ⟨z, ?_⟩
    unfold c
    rw [Basis.unitsSMul_apply]
    change (z : ℚ) = (d.val : ℚ) * (b i).val j
    simpa only [algebraMap_int_eq, Int.coe_castRingHom, zsmul_eq_mul] using hz
  choose a ha using ex
  have he : ((of a).map (Int.castRingHom ℚ)).row = L.subtype ∘ c :=
    funext fun i ↦ funext (ha i)
  refine ⟨of a, ?_, ?_⟩
  · rw [he]
    exact c.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  · rw [rowSpace, he, Set.range_comp, ← map_span, c.span_eq, map_subtype_top]

theorem Presents.exists_ne_zero (h : Presents A L) : ∃ I, magnitude A I ≠ 0 := by
  have hi : LinearIndependent ℚ (A.map (Int.castRingHom ℚ))ᵀ.col := h.1
  obtain ⟨I, hI⟩ := (independent_iff_square _).mp hi
  rw [← transpose_submatrix, det_transpose] at hI
  have hcast : ((A.submatrix id I).det : ℚ) ≠ 0 := by
    rw [Int.cast_det]
    exact hI
  exact ⟨I, Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hcast)⟩

theorem Presents.content_pos (h : Presents A L) : 0 < content A :=
  Nat.pos_of_ne_zero (content_ne_zero h.exists_ne_zero)

theorem content_dvd (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    content A ∣ magnitude A I := Finset.gcd_dvd (mem_univ I)

theorem content_mul_normalized (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    content A * normalized A I = magnitude A I :=
  Nat.mul_div_cancel' (content_dvd A I)

theorem normalized_ne_zero_iff (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    normalized A I ≠ 0 ↔ magnitude A I ≠ 0 := by
  constructor
  · intro h hz
    exact h (by rw [normalized, hz, Nat.zero_div])
  · rw [← content_mul_normalized A I]
    exact right_ne_zero_of_mul

end GroupOptimization.GeneralDeltaIP.Cap
