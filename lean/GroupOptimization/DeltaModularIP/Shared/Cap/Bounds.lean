import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Normalized full minors of rational spaces

The labels need no order. We use all lists of columns of length equal to the
number of rows. Permutations do not change magnitudes, and repeated indices
contribute zeros, irrelevant to the gcd and omitted from the spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Finset

variable {ι : Type} {r : ℕ}

/-- Rational row space of an integral matrix. -/
def rowSpace (A : Matrix (Fin r) ι ℤ) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)

/-- The integral rows are a basis over ℚ. They need not generate the integer lattice. -/
def Presents (A : Matrix (Fin r) ι ℤ) (L : Submodule ℚ (ι → ℚ)) : Prop :=
  LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row ∧ rowSpace A = L

/-- Magnitude before gcd normalization. In rank zero the empty determinant is one. -/
def magnitude (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) : ℕ :=
  (A.submatrix id I).det.natAbs

variable [Fintype ι]

/-- Content of the list of full minors. -/
def content (A : Matrix (Fin r) ι ℤ) : ℕ := univ.gcd (magnitude A)

/-- Primitive absolute Plücker coordinate on an ordered list of labels. -/
def normalized (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) : ℕ :=
  magnitude A I / content A

/-- The nonzero normalized full minors, with no multiplicities. -/
def matrixSpectrum (A : Matrix (Fin r) ι ℤ) : Set ℕ :=
  {d | d ≠ 0 ∧ ∃ I, normalized A I = d}

/-- Spectrum of a rational subspace, witnessed by an integral row basis. -/
def spectrum (L : Submodule ℚ (ι → ℚ)) : Set ℕ :=
  {d | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ d ∈ matrixSpectrum A}

/-- The cap is the largest entry of the finite, nonempty spectrum. -/
def rho (L : Submodule ℚ (ι → ℚ)) : ℕ := sSup (spectrum L)

/-- An integral presentation with every normalized full minor at most `D`. -/
def AtMost (L : Submodule ℚ (ι → ℚ)) (D : ℕ) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ ∀ I, normalized A I ≤ D

end GroupOptimization.DeltaModularIP.Shared.Cap

end

/-!
# Integral presentations of rational subspaces

Clear denominators in a rational basis. The nonsingular-minor criterion from
Paper II applies over ℚ, and gives positive content in every dimension.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cap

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

end GroupOptimization.DeltaModularIP.Shared.Cap

end

/-!
# Independence of the normalized coordinates and spectrum

Two lists of minors can agree up to scale with different index types, for
instance for dual spaces. Their gcds have the same scale relation. We first
prove this list comparison and then specialize to rational row operations.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cap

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

end GroupOptimization.DeltaModularIP.Shared.Cap

end

/-!
# The cap bound, its maximum and the input promise

The existential bound may be checked in any integral presentation. Its
numerical value agrees with the height of the corresponding real column
space in Paper II. For an input matrix the unnormalized minor promise
bounds the cap of its column space.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Finset Module
open GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r D E : ℕ}
variable {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

theorem spectrum_finite (L : Submodule ℚ (ι → ℚ)) : (spectrum L).Finite := by
  obtain ⟨A, hA⟩ := exists_presentation L
  rw [hA.spectrum_eq]
  exact (Set.finite_range (normalized A)).subset fun _ hd ↦ hd.2

theorem spectrum_nonempty (L : Submodule ℚ (ι → ℚ)) : (spectrum L).Nonempty := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨I, hI⟩ := hA.exists_ne_zero
  rw [hA.spectrum_eq]
  exact ⟨_, (normalized_ne_zero_iff A I).mpr hI, I, rfl⟩

theorem rho_mem_spectrum (L : Submodule ℚ (ι → ℚ)) : rho L ∈ spectrum L :=
  Nat.sSup_mem (spectrum_nonempty L) (spectrum_finite L).bddAbove

theorem pos_of_mem_spectrum {d : ℕ} (h : d ∈ spectrum L) : 0 < d := by
  obtain ⟨_, _, _, hd⟩ := h
  exact Nat.pos_of_ne_zero hd.1

theorem rho_pos (L : Submodule ℚ (ι → ℚ)) : 0 < rho L :=
  pos_of_mem_spectrum (rho_mem_spectrum L)

theorem atMost_iff_spectrum : AtMost L D ↔ ∀ d ∈ spectrum L, d ≤ D := by
  constructor
  · rintro ⟨_, A, hA, hb⟩
    rw [hA.spectrum_eq]
    rintro _ ⟨_, I, rfl⟩
    exact hb I
  · intro h
    obtain ⟨A, hA⟩ := exists_presentation L
    refine ⟨_, A, hA, fun I ↦ ?_⟩
    by_cases hz : normalized A I = 0
    · exact hz.trans_le (Nat.zero_le _)
    · exact h _ ⟨_, A, hA, hz, I, rfl⟩

theorem rho_le_iff : rho L ≤ D ↔ AtMost L D := by
  rw [atMost_iff_spectrum]
  exact ⟨fun h _ hd ↦ (le_csSup (spectrum_finite L).bddAbove hd).trans h,
    fun h ↦ h _ (rho_mem_spectrum L)⟩

theorem AtMost.mono (h : AtMost L D) (hd : D ≤ E) : AtMost L E :=
  rho_le_iff.mp ((rho_le_iff.mpr h).trans hd)

theorem AtMost.pos (h : AtMost L D) : 0 < D :=
  (rho_pos L).trans_le (rho_le_iff.mpr h)

theorem Presents.atMost_iff (hA : Presents A L) :
    AtMost L D ↔ ∀ I, normalized A I ≤ D := by
  constructor
  · intro h I
    by_cases hz : normalized A I = 0
    · exact hz.trans_le (Nat.zero_le _)
    · exact atMost_iff_spectrum.mp h _ ⟨_, A, hA, hz, I, rfl⟩
  · exact fun hb ↦ ⟨_, A, hA, hb⟩

theorem Presents.rho_eq (hA : Presents A L) :
    rho L = univ.sup (magnitude A) / content A := by
  obtain ⟨I, _⟩ := hA.exists_ne_zero
  obtain ⟨J, _, hJ⟩ := Finset.exists_mem_eq_sup univ ⟨I, mem_univ I⟩ (magnitude A)
  apply le_antisymm
  · rw [rho_le_iff, hA.atMost_iff]
    exact fun K ↦ Nat.div_le_div_right (Finset.le_sup (f := magnitude A) (mem_univ K))
  · rw [hJ]
    exact hA.atMost_iff.mp (rho_le_iff.mp le_rfl) J

@[simp] theorem normalized_zero_rows (A : Matrix (Fin 0) ι ℤ) (I : Fin 0 → ι) :
    normalized A I = 1 := by
  simp [normalized, content, magnitude, det_fin_zero]

@[simp] theorem spectrum_bot : spectrum (⊥ : Submodule ℚ (ι → ℚ)) = {1} := by
  have ex := exists_presentation (⊥ : Submodule ℚ (ι → ℚ))
  rw [finrank_bot] at ex
  obtain ⟨A, hA⟩ := ex
  rw [hA.spectrum_eq]
  ext d
  constructor
  · rintro ⟨_, I, rfl⟩
    exact normalized_zero_rows A I
  · rintro (rfl : d = 1)
    exact ⟨one_ne_zero, Fin.elim0, normalized_zero_rows A _⟩

@[simp] theorem rho_bot : rho (⊥ : Submodule ℚ (ι → ℚ)) = 1 := by
  rw [rho, spectrum_bot, csSup_singleton]

@[simp] theorem atMost_bot_iff : AtMost (⊥ : Submodule ℚ (ι → ℚ)) D ↔ 1 ≤ D := by
  rw [← rho_le_iff, rho_bot]

omit [Fintype ι] in
theorem presents_transpose (A : Matrix ι (Fin r) ℤ)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r) :
    Presents Aᵀ (rowSpace Aᵀ) := by
  refine ⟨?_, rfl⟩
  rw [transpose_map, row_transpose, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, ← rank_eq_finrank_span_cols, hr, Fintype.card_fin]

theorem atMost_transpose (A : Matrix ι (Fin r) ℤ)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r)
    (h : ∀ I : Fin r → ι, (A.submatrix I id).det.natAbs ≤ D) :
    AtMost (rowSpace Aᵀ) D := by
  rw [(presents_transpose A hr).atMost_iff]
  intro I
  apply (Nat.div_le_self _ _).trans
  rw [magnitude, ← transpose_submatrix, det_transpose]
  exact h I

end GroupOptimization.DeltaModularIP.Shared.Cap

end
