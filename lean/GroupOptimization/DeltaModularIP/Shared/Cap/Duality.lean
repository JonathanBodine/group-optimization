import GroupOptimization.DeltaModularIP.Shared.Binary.LinearWidth

/-!
# Ordered lists respecting a cut

The first group of positions reads the projected coordinates, and the second
reads the complementary section. A common bijection specifies the row and
column order for the block determinant.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Binary

variable {ι : Type} {r p q : ℕ} {S : Set ι}

def cutList (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) :
    Fin r → ι := Sum.elim (fun i ↦ (I i).val) (fun j ↦ (J j).val) ∘ e.symm

@[simp] theorem cutList_inl (e : (Fin p ⊕ Fin q) ≃ Fin r)
    (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) (i : Fin p) :
    cutList e I J (e (.inl i)) = (I i).val := by simp [cutList]

@[simp] theorem cutList_inr (e : (Fin p ⊕ Fin q) ≃ Fin r)
    (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) (j : Fin q) :
    cutList e I J (e (.inr j)) = (J j).val := by simp [cutList]

variable [Fintype ι] {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

theorem Presents.cut_ranks (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) : p + q = r := by
  rw [← hA.dim, ← hB.dim, ← hC.dim, add_comm, finrank_sectionSpace_add_finrank_project]

noncomputable def Presents.cutEquiv (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) : (Fin p ⊕ Fin q) ≃ Fin r :=
  Fintype.equivOfCardEq (by simp [hA.cut_ranks hB hC])

end GroupOptimization.DeltaModularIP.Shared.Cap

/-!
# Factorization of the minors selected by a cut

Lift a basis of the projection and a basis of the section to the original
space. In these rational coordinates every selected minor has block triangular
form. Eliminating the determinant of the change of basis gives a proportionality
identity over the natural numbers, without choosing a denominator.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Cap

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

end GroupOptimization.DeltaModularIP.Shared.Cap

/-!
# The integer multiplier across a cut

Taking a gcd in each index of the determinant product leaves exactly the
product of the two contents. This yields a positive *integer* multiplier
for all normalized minors on the cut. Any common divisor of these minors
divides the multiplier too, which is useful for binary rank loss.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Binary Finset

variable {ι : Type} [Fintype ι] {r p q : ℕ} {S : Set ι}
variable [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
variable {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

private theorem dvd_mul_content {a d : ℕ} (h : ∀ I, d ∣ a * magnitude A I) :
    d ∣ a * content A := by
  have he : d ∣ univ.gcd (fun I ↦ a * magnitude A I) :=
    Finset.dvd_gcd fun I _ ↦ h I
  simpa only [content, Finset.gcd_mul_left, normalize_eq] using he

/-- The same integer works for all column lists, even those giving zero
determinants. A known common divisor `d` can be factored out of it. -/
theorem Presents.normalized_cut_multiple (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r)
    {d : ℕ} (hd : ∀ I J, d ∣ normalized A (cutList (S := S) e I J)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∀ I J,
      normalized A (cutList e I J) = m * normalized B I * normalized C J := by
  obtain ⟨a, b, ha, hb, h⟩ := hA.cut_scale hB hC e
  have hdvd : a * content A * d ∣ b * (content B * content C) := by
    rw [← mul_assoc]
    apply dvd_mul_content
    intro J
    rw [mul_right_comm b]
    apply dvd_mul_content
    intro I
    rw [mul_right_comm b, mul_assoc b, ← h, ← content_mul_normalized A, ← mul_assoc a]
    exact mul_dvd_mul_left _ (hd I J)
  obtain ⟨k, hk⟩ := hdvd
  rw [mul_assoc (a * content A)] at hk
  have hpos : 0 < d * k := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (hk ▸ (Nat.mul_pos hb (Nat.mul_pos hB.content_pos hC.content_pos)).ne'))
  refine ⟨d * k, hpos, dvd_mul_right _ _, fun I J ↦ ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hA.content_pos)
  calc
    a * content A * normalized A (cutList e I J)
        = b * (magnitude B I * magnitude C J) := by
            rw [mul_assoc, content_mul_normalized, h]
    _ = b * (content B * content C) * (normalized B I * normalized C J) := by
          rw [← content_mul_normalized B, ← content_mul_normalized C]
          ac_rfl
    _ = _ := by rw [hk]; ac_rfl

end GroupOptimization.DeltaModularIP.Shared.Cap

/-!
# Complementary normalized minors

Paper II's integer identity compares products of complementary minors.
The scale comparison of `Invariance` upgrades it to equality of each
normalized coordinate, including the zero entries.
Thus taking the rational perpendicular preserves the entire spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cap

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

end GroupOptimization.DeltaModularIP.Shared.Cap

end

/-!
# Cap descent under projection and section

For a cut with projected side `Sᶜ` and section side `S`, the spectrum of
the original space contains a common positive multiple of every product
of entries of the two smaller spectra. In particular the two caps have
product at most the original cap.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Binary

variable {ι : Type} [Fintype ι] {r p q D : ℕ} {S : Set ι}
variable [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
variable {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

/-- The multiplier from normalized coordinates works simultaneously
for all pairs of spectral values. -/
theorem Presents.spectrum_cut_multiple (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r)
    {d : ℕ} (hd : ∀ I J, d ∣ normalized A (cutList (S := S) e I J)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∀ x ∈ spectrum (project L Sᶜ),
      ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨m, hm, hd', hh⟩ := hA.normalized_cut_multiple hB hC e hd
  refine ⟨m, hm, hd', ?_⟩
  rw [hA.spectrum_eq, hB.spectrum_eq, hC.spectrum_eq]
  rintro _ ⟨hi, I, rfl⟩ _ ⟨hj, J, rfl⟩
  exact ⟨mul_ne_zero (mul_ne_zero hm.ne' hi) hj, cutList e I J, hh I J⟩

theorem spectrum_cut (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ spectrum (project L Sᶜ),
      ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨B, hB⟩ := exists_presentation (project L Sᶜ)
  obtain ⟨C, hC⟩ := exists_presentation (sectionSpace L S)
  obtain ⟨m, hm, _, hh⟩ :=
    hA.spectrum_cut_multiple hB hC (hA.cutEquiv hB hC) (fun _ _ ↦ one_dvd _)
  exact ⟨m, hm, hh⟩

theorem rho_project_mul_section_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  obtain ⟨m, hm, hh⟩ := spectrum_cut L S
  have hmem := hh _ (rho_mem_spectrum _) _ (rho_mem_spectrum _)
  rw [mul_assoc] at hmem
  exact (Nat.le_mul_of_pos_left _ hm).trans (le_csSup (spectrum_finite L).bddAbove hmem)

theorem rho_section_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    rho (sectionSpace L S) ≤ rho L := by
  classical
  exact (Nat.le_mul_of_pos_left _ (rho_pos _)).trans (rho_project_mul_section_le L S)

theorem rho_project_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    rho (project L S) ≤ rho L := by
  rw [← rho_dual (project L S), dual_project]
  exact (rho_section_le (dual L) S).trans_eq (rho_dual L)

theorem AtMost.project (h : AtMost L D) (S : Set ι) [Fintype S] :
    AtMost (Binary.project L S) D :=
  rho_le_iff.mp ((rho_project_le L S).trans (rho_le_iff.mpr h))

theorem AtMost.sectionSpace (h : AtMost L D) (S : Set ι) [Fintype S] :
    AtMost (Binary.sectionSpace L S) D :=
  rho_le_iff.mp ((rho_section_le L S).trans (rho_le_iff.mpr h))

end GroupOptimization.DeltaModularIP.Shared.Cap

/-! # Primitive spectra and cardinality

Fixing the largest value on the opposite shore embeds the child's spectrum
in the parent by multiplication. If that embedding is onto, its multiplier
divides every normalized full minor and therefore equals one.
-/

set_option autoImplicit false


/-! # Nonzero maximal minors of a block diagonal matrix

A surviving term of the determinant expansion matches each row with
a column from its own summand. The same permutation groups the columns
into the two square blocks, including blocks of size zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap

open Matrix Finset

variable {ι κ : Type} {r s : ℕ}

def block (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    Matrix (Fin (r+s)) (ι ⊕ κ) ℤ :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id

private theorem matching {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm α, ∀ i, M i (σ i) ≠ 0 := by
  rw [← det_transpose, det_apply] at h
  obtain ⟨σ,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ,fun i hi ↦ nz ?_⟩
  rw [prod_eq_zero (f := fun j ↦ Mᵀ (σ j) j) (mem_univ i) hi, smul_zero]

private theorem factor_det (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ)
    (f : Fin r ⊕ Fin s → ι ⊕ κ)
    (nz : ((fromBlocks A 0 0 B).submatrix id f).det ≠ 0) :
    ∃ I J, ((fromBlocks A 0 0 B).submatrix id f).det.natAbs =
      magnitude A I * magnitude B J := by
  let M := (fromBlocks A 0 0 B).submatrix id f
  obtain ⟨σ,hσ⟩ := matching M nz
  have left (i : Fin r) : ∃ x, f (σ (.inl i)) = Sum.inl x := by
    have hi := hσ (.inl i)
    cases eq : f (σ (.inl i)) with
    | inl x => exact ⟨x,rfl⟩
    | inr y => simp [M,eq] at hi
  have right (j : Fin s) : ∃ y, f (σ (.inr j)) = Sum.inr y := by
    have hj := hσ (.inr j)
    cases eq : f (σ (.inr j)) with
    | inl x => simp [M,eq] at hj
    | inr y => exact ⟨y,rfl⟩
  choose I hI using left
  choose J hJ using right
  have eq : M.submatrix (Equiv.refl _) σ =
      fromBlocks (A.submatrix id I) 0 0 (B.submatrix id J) := by
    ext (i|i) (j|j) <;> simp [M,hI,hJ]
  have hd : |(M.submatrix (Equiv.refl _) σ).det| = |M.det| := by
    rw [abs_det_submatrix_equiv_equiv]
  rw [eq,det_fromBlocks_zero₂₁] at hd
  exact ⟨I,J,by simpa only [M, magnitude, Int.natAbs_abs, Int.natAbs_mul]
    using congrArg Int.natAbs hd.symm⟩

theorem block_bound {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) κ ℤ} {p q : ℕ}
    (ha : ∀ I, magnitude A I ≤ p) (hb : ∀ J, magnitude B J ≤ q)
    (f : Fin (r+s) → ι ⊕ κ) : magnitude (block A B) f ≤ p * q := by
  let g := f ∘ finSumFinEquiv
  have eq : ((block A B).submatrix id f).submatrix finSumFinEquiv finSumFinEquiv =
      (fromBlocks A 0 0 B).submatrix id g := by
    ext i j
    simp [block,g]
  rw [magnitude, ← det_submatrix_equiv_self finSumFinEquiv, eq]
  by_cases h : ((fromBlocks A 0 0 B).submatrix id g).det = 0
  · simp [h]
  obtain ⟨I,J,he⟩ := factor_det A B g h
  exact he.trans_le (Nat.mul_le_mul (ha I) (hb J))

end GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap
