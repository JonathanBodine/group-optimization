import GroupOptimization.DeltaModularIP.Shared.Cap.Duality

/-!
# Odd normalized coordinates detect binary bases

On a presentation with odd content, the given rows already generate the
saturated reduction. Changing to such a presentation then identifies every
odd normalized minor of an arbitrary presentation with a binary basis.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

omit [Fintype ι] in
theorem odd_magnitude_iff (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    (¬ 2 ∣ magnitude A I) ↔
      ((A.map (Int.castRingHom (ZMod 2))).submatrix id I).det ≠ 0 := by
  have he : ((A.submatrix id I).det : ZMod 2) =
      ((A.map (Int.castRingHom (ZMod 2))).submatrix id I).det := by
    rw [Int.cast_det]
    rfl
  rw [← he, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simp [magnitude]

theorem binary_independent_of_odd_content (hc : ¬ 2 ∣ content A) :
    LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row := by
  apply (independent_iff_square (A.map (Int.castRingHom (ZMod 2)))ᵀ).mpr
  by_contra hn
  apply hc
  apply Finset.dvd_gcd
  intro I _
  by_contra hi
  exact hn ⟨I, by rw [← transpose_submatrix, det_transpose]; exact (odd_magnitude_iff A I).mp hi⟩

theorem rowSpace_eq_modTwo_of_odd_content (hA : Presents A L) (hc : ¬ 2 ∣ content A) :
    Binary.rowSpace A = modTwo L := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine mem_modTwo.mpr ⟨A i, ?_, rfl⟩
    rw [← hA.2]
    exact subset_span ⟨i, rfl⟩
  · rw [Binary.rowSpace, finrank_span_eq_card (binary_independent_of_odd_content hc),
      Fintype.card_fin, finrank_modTwo, hA.dim]

theorem odd_normalized_iff_binary_basis (hA : Presents A L) (I : Fin r → ι) :
    (¬ 2 ∣ normalized A I) ↔
      (modTwo L).map (LinearMap.funLeft (ZMod 2) (ZMod 2) I) = ⊤ := by
  obtain ⟨s, B, hB, hc⟩ := exists_presentation_odd_content L
  have he : s = r := hB.dim.symm.trans hA.dim
  subst s
  have hd : 2 ∣ normalized B I ↔ 2 ∣ magnitude B I := by
    rw [← content_mul_normalized B I, Nat.prime_two.dvd_mul, or_iff_right hc]
  rw [hA.normalized_eq hB, hd, odd_magnitude_iff, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
    ← rowSpace_eq_modTwo_of_odd_content hB hc, Binary.rowSpace, Submodule.map_span,
    ← Set.range_comp]
  let T := span (ZMod 2) (Set.range ((B.map (Int.castRingHom (ZMod 2))).submatrix id I).row)
  change r = finrank (ZMod 2) T ↔ T = ⊤
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, finrank_pi, Fintype.card_fin]
    exact h.symm
  · intro h
    rw [h, finrank_top, finrank_pi, Fintype.card_fin]

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Cap one gives a totally unimodular presentation

Pivot over the rationals on any nonsingular full minor. Every full minor of
the new chart is a ratio with numerator zero or of the same absolute value
as the denominator. Completing partial minors proves total unimodularity,
so the chart is integral and its identity columns certify odd content.
-/

set_option autoImplicit false

open Matrix Module Submodule

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

private theorem magnitude_eq_of_atMost_one (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) : magnitude A I = content A := by
  have hn := (normalized_ne_zero_iff A I).mpr hI
  have hu := hA.atMost_iff.mp hL I
  rw [← content_mul_normalized A I, show normalized A I = 1 by omega, mul_one]

private theorem chart_sign (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) (J : Fin r → ι) (a : ℚ)
    (ha : a * (A.submatrix id I).det = (A.submatrix id J).det) :
    a ∈ Set.range SignType.cast := by
  have hn : ((A.submatrix id I).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI)
  by_cases hj : magnitude A J = 0
  · have hz := Int.natAbs_eq_zero.mp hj
    rw [hz, Int.cast_zero] at ha
    exact ⟨0, (eq_zero_of_ne_zero_of_mul_right_eq_zero hn ha).symm⟩
  have habs := (magnitude_eq_of_atMost_one hA hL hj).trans
    (magnitude_eq_of_atMost_one hA hL hI).symm
  rcases Int.natAbs_eq_natAbs_iff.mp habs with he | he
  · refine ⟨1, mul_right_cancel₀ hn ?_⟩
    rw [ha, he]
    simp
  · refine ⟨-1, mul_right_cancel₀ hn ?_⟩
    rw [ha, he]
    simp

/-- Normalize on a chosen nonsingular minor, without assuming the given
integer rows generate the full lattice. -/
theorem exists_rational_tu_chart (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) :
    ∃ T : Matrix (Fin r) ι ℚ, T.IsTotallyUnimodular ∧ T.submatrix id I = 1 ∧
      ∀ i, T.row i ∈ L := by
  let M := A.map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hd (J : Fin r → ι) : ((A.submatrix id J).det : ℚ) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have hp : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, ← hd I]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI)
  let T := P⁻¹ * M
  have ht : T.submatrix id I = 1 := by
    rw [show T = P⁻¹ * M from rfl, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul P hp
  refine ⟨T, isTotallyUnimodular_of_identity ht ?_, ht, ?_⟩
  · intro J
    apply chart_sign hA hL hI J
    have he := congrArg Matrix.det ht
    unfold T at he ⊢
    rw [hd I, hd J, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, det_mul, mul_right_comm]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul,
      det_one] at he
    rw [he, one_mul]
  · intro i
    rw [← hA.2, rowSpace_eq_range]
    exact ⟨P⁻¹ i, by rw [mulVecLin_apply, mulVec_transpose]; rfl⟩

omit [Fintype ι] in
theorem integral_of_rational_tu {T : Matrix (Fin r) ι ℚ} (hT : T.IsTotallyUnimodular) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.map (Int.castRingHom ℚ) = T := by
  choose s hs using fun i j => hT.apply i j
  let B : Matrix (Fin r) ι ℤ := Matrix.of fun i j => (s i j : ℤ)
  have hb : B.map (Int.castRingHom ℚ) = T := by
    ext i j
    change (((s i j : ℤ)) : ℚ) = T i j
    rw [SignType.intCast_cast]
    exact hs i j
  refine ⟨B, ?_, hb⟩
  rw [isTotallyUnimodular_iff]
  intro k f g
  obtain ⟨u, hu⟩ := (isTotallyUnimodular_iff T).mp hT k f g
  refine ⟨u, Int.cast_injective (α := ℚ) ?_⟩
  rw [SignType.intCast_cast, Int.cast_det]
  rw [← hb] at hu
  exact hu

theorem exists_tu_presentation_of_atMost_one (hL : AtMost L 1) :
    ∃ (r : ℕ) (B : Matrix (Fin r) ι ℤ) (I : Fin r → ι),
      Presents B L ∧ B.IsTotallyUnimodular ∧ B.submatrix id I = 1 := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨I, hI⟩ := hA.exists_ne_zero
  obtain ⟨T, hT, hti, ht⟩ := exists_rational_tu_chart hA hL hI
  obtain ⟨B, hb, he⟩ := integral_of_rational_tu hT
  subst T
  have hi : LinearIndependent ℚ (B.map (Int.castRingHom ℚ)).row := by
    apply (independent_iff_square (B.map (Int.castRingHom ℚ))ᵀ).mpr
    exact ⟨I, by rw [← transpose_submatrix, det_transpose, hti, det_one]; exact one_ne_zero⟩
  refine ⟨_, B, I, ⟨hi, ?_⟩, hb, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ht i
    · rw [rowSpace, finrank_span_eq_card hi, Fintype.card_fin]
  · ext i j
    apply Int.cast_injective (α := ℚ)
    have h := congrArg (fun X => X i j) hti
    simpa [Matrix.one_apply] using h

theorem regular_modTwo_of_atMost_one (hL : AtMost L 1) : Binary.Regular (modTwo L) := by
  obtain ⟨r, B, I, hb, ht, hi⟩ := exists_tu_presentation_of_atMost_one hL
  refine ⟨r, B, ht, rowSpace_eq_modTwo_of_odd_content hb ?_⟩
  intro h
  have hd := h.trans (content_dvd B I)
  simp [magnitude, hi] at hd

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Powers of two in normalized minors respecting a cut

The projected coordinates of the restricted rows contribute at most the
binary projection rank. The remaining positions each contribute at most one
dimension. Therefore the whole projected rank loss divides every such minor
as a power of two, including after normalization.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] {r p q : ℕ} {S : Set ι} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

/-- Arbitrary right-hand coordinates together with a restricted binary word. -/
private def assemble (U : Submodule (ZMod 2) (↥(Sᶜ : Set ι) → ZMod 2))
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) :
    (U × (Fin q → ZMod 2)) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun z := Sum.elim (fun i => z.1.val (I i)) z.2 ∘ e.symm
  map_add' _ _ := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp
  map_smul' _ _ := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp

theorem pow_two_dvd_cut_magnitude (hA : Presents A L)
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S)
    (hp : finrank ℚ (project L Sᶜ) = p) :
    2 ^ (p - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ magnitude A (cutList e I J) := by
  classical
  let U := project (modTwo L) Sᶜ
  let F := assemble U e I
  let B := A.submatrix id (cutList e I J)
  have h (i : Fin r) : (fun j => (B i j : ZMod 2)) ∈ LinearMap.range F := by
    have hi : (fun j => (A i j : ℚ)) ∈ L := by
      rw [← hA.2]
      exact subset_span ⟨i, rfl⟩
    have hm : (fun j => (A i j : ZMod 2)) ∈ modTwo L := mem_modTwo.mpr ⟨A i, hi, rfl⟩
    let z : U := ⟨_, mem_project.mpr ⟨_, hm, rfl⟩⟩
    refine ⟨(z, fun j => (A i (J j) : ZMod 2)), ?_⟩
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    cases j <;> simp [F, assemble, B, z]
  have hu := LinearMap.finrank_range_le F
  rw [Module.finrank_prod, finrank_pi, Fintype.card_fin] at hu
  have hr : p + q = r := by simpa using Fintype.card_congr e
  have hs : finrank (ZMod 2) U ≤ p := (finrank_project_modTwo_le L Sᶜ).trans_eq hp
  have hd : p - finrank (ZMod 2) U + finrank (ZMod 2) (LinearMap.range F) ≤
      Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  simpa [magnitude, B, U] using Int.natAbs_dvd_natAbs.mpr (pow_two_dvd_det B _ h hd)

/-- The same divisibility holds for any presentation after dividing by the
content, by switching to a basis whose content is odd. -/
theorem pow_two_dvd_cut_normalized (hA : Presents A L)
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S)
    (hp : finrank ℚ (project L Sᶜ) = p) :
    2 ^ (p - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ normalized A (cutList e I J) := by
  obtain ⟨s, B, hB, hc⟩ := exists_presentation_odd_content L
  have he : s = r := hB.dim.symm.trans hA.dim
  subst s
  rw [hA.normalized_eq hB]
  exact pow_two_dvd_normalized hc _ (pow_two_dvd_cut_magnitude hB e I J hp)

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Cap descent with a factor for each lost binary rank

The multiplier for the product of the spectra is
divisible by the full power of two forced by the projected rank loss.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
  [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

theorem spectrum_cut_with_rank_loss :
    ∃ m : ℕ, 0 < m ∧
      2 ^ (finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ m ∧
      ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨B, hB⟩ := exists_presentation (project L Sᶜ)
  obtain ⟨C, hC⟩ := exists_presentation (sectionSpace L S)
  apply hA.spectrum_cut_multiple hB hC (hA.cutEquiv hB hC)
  exact fun I J => pow_two_dvd_cut_normalized hA _ I J rfl

theorem rank_loss_pow_mul_rho_project_mul_section_le :
    2 ^ (finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)) *
      rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  obtain ⟨m, hm, hd, h⟩ := spectrum_cut_with_rank_loss L S
  have hmem := h _ (rho_mem_spectrum _) _ (rho_mem_spectrum _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hm hd))).trans
    (le_csSup (spectrum_finite L).bddAbove hmem)

theorem twice_rho_project_mul_section_le_of_rank_loss
    (h : finrank (ZMod 2) (project (modTwo L) Sᶜ) < finrank ℚ (project L Sᶜ)) :
    2 * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  have hd := Nat.sub_pos_of_lt h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_one] at hp
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)).trans
    (rank_loss_pow_mul_rho_project_mul_section_le L S)

end GroupOptimization.DeltaModularIP.Shared.Saturation
