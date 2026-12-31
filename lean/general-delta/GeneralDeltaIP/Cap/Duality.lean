import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Binary.Duality

/-!
# Complementary normalized minors

Paper II's integer identity compares products of complementary minors.
The scale comparison of `Invariance` upgrades it to equality of each
normalized coordinate, including the zero entries (fact 031b97f566ba64f9).
Thus taking the rational perpendicular preserves the entire spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary
open GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r s D : ℕ}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}
variable {L : Submodule ℚ (ι → ℚ)}

theorem dual_rowSpace (A : Matrix (Fin r) ι ℤ) :
    dual (rowSpace A) = LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin := by
  ext x
  rw [mem_dual, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    ext i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h y hy
    rw [rowSpace_eq_range] at hy
    obtain ⟨v, rfl⟩ := hy
    rw [mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, h,
      zero_dotProduct]

theorem Presents.orthogonal (hA : Presents A L) (hB : Presents B (dual L)) :
    A * Bᵀ = 0 := by
  ext i j
  have hj : (B.map (Int.castRingHom ℚ)).row j ∈ rowSpace B :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [hB.2, ← hA.2, dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply] at hj
  apply Int.cast_injective (α := ℚ)
  rw [Matrix.zero_apply, Int.cast_zero]
  exact ((Int.castRingHom ℚ).map_mulVec A (B.row j) i).trans (congrFun hj i)

theorem Presents.complementary_ranks (hA : Presents A L) (hB : Presents B (dual L)) :
    r + s = Fintype.card ι := by
  rw [← hA.dim, ← hB.dim, finrank_add_finrank_dual]

omit [Fintype ι] in
theorem injective_of_magnitude_ne_zero {I : Fin r → ι} (hI : magnitude A I ≠ 0) :
    Function.Injective I := by
  rw [magnitude_eq_magn] at hI
  exact injective_of_det (Int.natAbs_ne_zero.mp hI)

/-- Every complementary pair of ordered lists has equal normalized
coordinates, even if the minor is zero or one list is empty. -/
theorem Presents.normalized_complementary (hA : Presents A L)
    (hB : Presents B (dual L)) (e : Split ι r s) :
    normalized A (left e) = normalized B (right e) := by
  have hd := hA.complementary_ranks hB
  have ho : (Aᵀ)ᵀ * Bᵀ = 0 := by rw [transpose_transpose, hA.orthogonal hB]
  obtain ⟨I, hI⟩ := hA.exists_ne_zero
  obtain ⟨J, hJ⟩ := hB.exists_ne_zero
  obtain ⟨f, rfl⟩ := extend_left hd (injective_of_magnitude_ne_zero hI)
  obtain ⟨g, rfl⟩ := extend_right hd (injective_of_magnitude_ne_zero hJ)
  have scale (w : Split ι r s) :
      magnitude B (right f) * magnitude A (left w) =
      magnitude A (left f) * magnitude B (right w) := by
    rw [mul_comm]
    simp only [magnitude_eq_magn, complementary ho w f]
  have hb := left_ne_zero_of_mul ((scale g).symm ▸ mul_ne_zero hI hJ)
  refine normalized_eq_of_scaled hb hI ?_ ?_ (scale e)
  · intro K hK
    obtain ⟨w, rfl⟩ := extend_left hd (injective_of_magnitude_ne_zero hK)
    exact ⟨right w, scale w⟩
  · intro K hK
    obtain ⟨w, rfl⟩ := extend_right hd (injective_of_magnitude_ne_zero hK)
    exact ⟨left w, scale w⟩

private theorem spectrum_subset_dual (L : Submodule ℚ (ι → ℚ)) :
    spectrum L ⊆ spectrum (dual L) := by
  obtain ⟨B, hB⟩ := exists_presentation (dual L)
  rintro _ ⟨r, A, hA, hn, I, rfl⟩
  have hi := injective_of_magnitude_ne_zero ((normalized_ne_zero_iff A I).mp hn)
  obtain ⟨e, rfl⟩ := extend_left (hA.complementary_ranks hB) hi
  exact ⟨_, B, hB, hn, right e, (hA.normalized_complementary hB e).symm⟩

@[simp] theorem spectrum_dual (L : Submodule ℚ (ι → ℚ)) :
    spectrum (dual L) = spectrum L := by
  refine Set.Subset.antisymm ?_ (spectrum_subset_dual L)
  simpa only [dual_dual] using spectrum_subset_dual (dual L)

@[simp] theorem rho_dual (L : Submodule ℚ (ι → ℚ)) : rho (dual L) = rho L := by
  rw [rho, spectrum_dual, rho]

@[simp] theorem atMost_dual_iff : AtMost (dual L) D ↔ AtMost L D := by
  rw [← rho_le_iff, rho_dual, rho_le_iff]

@[simp] theorem spectrum_top : spectrum (⊤ : Submodule ℚ (ι → ℚ)) = {1} := by
  have h : dual (⊥ : Submodule ℚ (ι → ℚ)) = ⊤ := by
    ext x
    simp [mem_dual]
  rw [← h, spectrum_dual, spectrum_bot]

@[simp] theorem rho_top : rho (⊤ : Submodule ℚ (ι → ℚ)) = 1 := by
  rw [rho, spectrum_top, csSup_singleton]

@[simp] theorem atMost_top_iff : AtMost (⊤ : Submodule ℚ (ι → ℚ)) D ↔ 1 ≤ D := by
  rw [← rho_le_iff, rho_top]

/-- The cap bound required for the rational kernel on the constraint labels. -/
theorem atMost_ker (A : Matrix ι (Fin r) ℤ)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r)
    (h : ∀ I : Fin r → ι, (A.submatrix I id).det.natAbs ≤ D) :
    AtMost (LinearMap.ker (A.map (Int.castRingHom ℚ))ᵀ.mulVecLin) D := by
  rw [← transpose_map, ← dual_rowSpace, atMost_dual_iff]
  exact atMost_transpose A hr h

end GroupOptimization.GeneralDeltaIP.Cap
