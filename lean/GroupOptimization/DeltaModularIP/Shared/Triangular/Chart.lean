import GroupOptimization.Affine.Ternary
import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair

/-!
# Zero pairing rules out full determinants congruent to two modulo four

Choose a nonzero binary relation on the selected columns. Replacing one
of its participating columns by the half-sum halves the determinant.
Every parameter vanishing on the selected columns gives a disjoint test,
so the half-sum remains in their binary span. Thus the new determinant
is still even. The original determinant was divisible by four.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule Binary

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix (Fin r) ι ℤ}

/-- If an integral combination supported on the selected columns is even,
its half still reduces into their binary span whenever the pairing vanishes. -/
theorem half_mem_span_of_zero (hz : maxLength A = 0) (I : Fin r → ι)
    {u : ι → ℤ} (hs : ∀ e, e ∉ Set.range I → u e = 0) {w : Fin r → ℤ}
    (hw : (2 : ℤ) • w = A *ᵥ u) :
    (fun i => (w i : ZMod 2)) ∈
      span (ZMod 2) (Set.range ((A.submatrix id I).map (Int.castRingHom (ZMod 2))).col) := by
  let x := fun e => (u e : ZMod 2)
  have hx : x ∈ dual (Binary.rowSpace A) := by
    rw [cycle_iff]
    funext i
    have h := congrArg (Int.cast : ℤ → ZMod 2) (congrFun hw.symm i)
    simpa [mulVec, dotProduct, x, show (2 : ZMod 2) = 0 by decide] using h
  rw [← dual_dual (span _ _)]
  apply mem_dual.mpr
  intro t ht
  have ht' (e : ι) (he : e ∈ Set.range I) : cocycle A t e = 0 := by
    obtain ⟨i, rfl⟩ := he
    rw [cocycle, vecMul, dotProduct_comm]
    exact mem_dual.mp ht _ (subset_span ⟨i, rfl⟩)
  have hd : Apart x (cocycle A t) := by
    intro e he
    exact ht' e (by_contra fun hn => he (by simp [x, hs e hn]))
  rw [← pairing_eq_of_twice hx hd (fun _ => rfl)
    (fun e he => hs e (fun hm => he (ht' e hm))) hw]
  exact maxLength_eq_zero_iff.mp hz _ hx _ hd

private theorem even_det_updateCol {M : Matrix (Fin r) (Fin r) ℤ}
    (hd : (M.map (Int.castRingHom (ZMod 2))).det = 0) (j : Fin r) {w : Fin r → ℤ}
    (hm : (fun i => (w i : ZMod 2)) ∈
      span (ZMod 2) (Set.range (M.map (Int.castRingHom (ZMod 2))).col)) :
    (2 : ℤ) ∣ (M.updateCol j w).det := by
  let N := M.map (Int.castRingHom (ZMod 2))
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).mp hm
  have he : (M.updateCol j w).map (Int.castRingHom (ZMod 2)) =
      N.updateCol j (fun k => ∑ i, c i • N k i) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp only [Matrix.map_apply, updateCol_self]
      simpa [N, Finset.sum_apply] using (congrFun hc i).symm
    · simp [N, updateCol_ne hl]
  have hdet := congrArg Matrix.det he
  rw [det_updateCol_sum, show N.det = 0 from hd, smul_zero] at hdet
  have hcast : ((M.updateCol j w).det : ZMod 2) = 0 := by
    rw [Int.cast_det]
    exact hdet
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast

/-- For a fixed lift with zero pairing, no full determinant is twice an
odd integer. Repeated labels are allowed. -/
theorem four_dvd_det_of_even (hz : maxLength A = 0) (I : Fin r → ι)
    (he : (2 : ℤ) ∣ (A.submatrix id I).det) :
    (4 : ℤ) ∣ (A.submatrix id I).det := by
  classical
  let M := A.submatrix id I
  let N := M.map (Int.castRingHom (ZMod 2))
  have hd : N.det = 0 := by
    have h : (M.det : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using he)
    rw [Int.cast_det] at h
    exact h
  have hdep : ¬ LinearIndependent (ZMod 2) N.col := by
    rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, hd]
    exact not_isUnit_zero
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hj' : digits c j = 1 := by
    have hcj := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hj
    rw [digits, hcj]
    decide
  let z := fun k => ∑ i, digits c i • M k i
  have hev (k : Fin r) : (2 : ℤ) ∣ z k := by
    have h : (z k : ZMod 2) = 0 := by
      simpa [z, N, Finset.sum_apply] using congrFun hc k
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose w hw using hev
  have hw' : z = (2 : ℤ) • w := funext hw
  let u : ι → ℤ := ∑ i, Pi.single (I i) (digits c i)
  have hsu (e : ι) (he : e ∉ Set.range I) : u e = 0 := by
    unfold u
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => Pi.single_eq_of_ne (fun h => he ⟨i, h.symm⟩) _)
  have hu : (2 : ℤ) • w = A *ᵥ u := by
    rw [← hw']
    unfold u
    rw [mulVec_sum]
    funext i
    simp [z, M, Finset.sum_apply, mulVec_single, mul_comm]
  have hd' := even_det_updateCol (M := M) hd j (half_mem_span_of_zero hz I hsu hu)
  have hdet : (M.updateCol j z).det = digits c j • M.det := M.det_updateCol_sum j (digits c)
  rw [hw', det_updateCol_smul, hj', one_smul] at hdet
  change (4 : ℤ) ∣ M.det
  omega

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# A signed chart from full minors modulo four

Normalize on any odd minor over ℤ/4ℤ. If every even full determinant is
divisible by four, no full determinant in the chart equals the residue
two. Completing smaller minors with identity columns propagates the same
exclusion, down to the individual entries. Lifting the entries as 0 or
±1 then permits the use of `Affine.NoTwo.tu` from Paper II.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Saturation

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}

/-- Smaller minors inherit the exclusion, including entries. -/
theorem no_two_of_identity {T : Matrix (Fin r) ι (ZMod 4)} {I : Fin r → ι}
    (hi : T.submatrix id I = 1) (hf : ∀ J : Fin r → ι, (T.submatrix id J).det ≠ 2)
    (k : ℕ) (f : Fin k → Fin r) (g : Fin k → ι) : (T.submatrix f g).det ≠ 2 := by
  by_cases hinj : Function.Injective f
  · obtain ⟨J, hJ⟩ := exists_full_minor_eq_of_identity hi f g hinj
    rw [← hJ]
    exact hf J
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    rw [det_zero_of_row_eq hne (by ext; simp [hij])]
    decide

/-- Signed representatives of a chart over ℤ/4ℤ avoiding the residue two
on all minors give an integral TU representative. -/
theorem exists_tu_of_no_two {T : Matrix (Fin r) ι (ZMod 4)}
    (h : ∀ k (f : Fin k → Fin r) (g : Fin k → ι), (T.submatrix f g).det ≠ 2) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.map (Int.castRingHom (ZMod 4)) = T := by
  have he (i : Fin r) (j : ι) : ∃ b : ℤ, |b| ≤ 1 ∧ (b : ZMod 4) = T i j := by
    have hn := h 1 (fun _ => i) (fun _ => j)
    rw [det_fin_one] at hn
    have hs : ∀ a : ZMod 4, a ≠ 2 → a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases hs (T i j) hn with hz | hp | hm
    · exact ⟨0, by decide, by simp [hz]⟩
    · exact ⟨1, by decide, by simp [hp]⟩
    · exact ⟨-1, by decide, by simp [hm]⟩
  choose b hb heq using he
  let B := Matrix.of b
  have hB : B.map (Int.castRingHom (ZMod 4)) = T := by ext i j; exact heq i j
  refine ⟨B, Affine.NoTwo.tu ?_ hb, hB⟩
  intro k f g hdet
  apply h k f g
  have hd : ((B.submatrix f g).det : ZMod 4) = (T.submatrix f g).det := by
    rw [← hB, Int.cast_det]
    rfl
  rw [← hd]
  rcases eq_or_eq_neg_of_abs_eq hdet with hp | hm
  · rw [hp]
    decide
  · rw [hm]
    decide

private def reduceFour : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

private theorem reduction_eq (A : Matrix (Fin r) ι ℤ) :
    (A.map (Int.castRingHom (ZMod 4))).map reduceFour = A.map (Int.castRingHom (ZMod 2)) := by
  ext i j
  change reduceFour (A i j : ZMod 4) = (A i j : ZMod 2)
  rw [map_intCast]

private theorem rowSpace_le_of_mod_four {B : Matrix (Fin r) ι ℤ}
    {P : Matrix (Fin r) (Fin r) (ZMod 4)}
    (h : B.map (Int.castRingHom (ZMod 4)) = P * A.map (Int.castRingHom (ZMod 4))) :
    Binary.rowSpace B ≤ Binary.rowSpace A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply mem_rowSpace_iff.mpr
  rw [← reduction_eq B, h, Matrix.map_mul, reduction_eq]
  exact ⟨(P.map reduceFour) i, rfl⟩

/-- Normalization by an odd full minor gives a signed TU lift with the same
binary space whenever the original full minors avoid two modulo four. -/
theorem regular_of_four_dvd {I : Fin r → ι} (hI : ¬ 2 ∣ Cap.magnitude A I)
    (h : ∀ J : Fin r → ι, (2 : ℤ) ∣ (A.submatrix id J).det → (4 : ℤ) ∣ (A.submatrix id J).det) :
    Binary.Regular (Binary.rowSpace A) := by
  let M := A.map (Int.castRingHom (ZMod 4))
  let P := M.submatrix id I
  have hd (J : Fin r → ι) : ((A.submatrix id J).det : ZMod 4) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have odd : reduceFour P.det ≠ 0 := by
    unfold P
    rw [← hd, map_intCast, Int.cast_det]
    exact (odd_magnitude_iff A I).mp hI
  have hu : P.det * P.det = 1 ∧ P.det * 2 = 2 :=
    (by decide : ∀ d : ZMod 4, reduceFour d ≠ 0 → d * d = 1 ∧ d * 2 = 2) _ odd
  have hp : IsUnit P.det := ⟨⟨P.det, P.det, hu.1, hu.1⟩, rfl⟩
  let T := P⁻¹ * M
  have ht : T.submatrix id I = 1 := by
    unfold T
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    exact nonsing_inv_mul P hp
  have hm : M = P * T := by
    unfold T
    rw [← Matrix.mul_assoc, mul_nonsing_inv P hp, Matrix.one_mul]
  have hf (J : Fin r → ι) : (T.submatrix id J).det ≠ 2 := by
    intro he
    have hJ : ((A.submatrix id J).det : ZMod 4) = 2 := by
      rw [hd, hm, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
        det_mul, he, hu.2]
    have h2 : ((A.submatrix id J).det : ZMod 2) = 0 := by
      rw [← map_intCast reduceFour, hJ]
      decide
    have h4 := h J (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2)
    have h0 : ((A.submatrix id J).det : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by simpa using h4)
    exact (by decide : (2 : ZMod 4) ≠ 0) (hJ.symm.trans h0)
  obtain ⟨B, hB, hT⟩ := exists_tu_of_no_two (no_two_of_identity ht hf)
  refine ⟨_, B, hB, le_antisymm (rowSpace_le_of_mod_four (P := P⁻¹) hT) ?_⟩
  apply rowSpace_le_of_mod_four (P := P)
  rw [hT]
  exact hm

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Logarithmic list bound for saturated binary reductions

An integral lift of a binary basis has odd content. Thus the full power
of two forced by the triangular tests survives normalization. Applying
this to a simultaneous presentation gives the bound
with no choice of an odd chart required.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Cap Saturation GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r k D : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {L : Submodule ℚ (ι → ℚ)}
  {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2} {I : Fin r → ι}

theorem Lifts.odd_content (h : Lifts A U) : ¬ 2 ∣ content A := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  exact fun he => hI (he.trans (content_dvd A I))

theorem Lifts.presents (h : Lifts A U) : Presents A (Cap.rowSpace A) := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  have hn : (A.submatrix id I).det ≠ 0 := by
    intro hz
    exact hI (by simp [magnitude, hz])
  refine ⟨(independent_iff_square (A.map (Int.castRingHom ℚ))ᵀ).mpr ⟨I, ?_⟩, rfl⟩
  rw [← transpose_submatrix, det_transpose]
  have he := Int.cast_ne_zero (α := ℚ) |>.mpr hn
  rw [Int.cast_det] at he
  exact he

theorem Lifts.modTwo_eq (h : Lifts A U) : modTwo (Cap.rowSpace A) = U :=
  (rowSpace_eq_modTwo_of_odd_content h.presents h.odd_content).symm.trans h.2

/-- Every triangular list forces a power of two in each adapted normalized
minor, even if the integral row basis itself is not saturated. -/
theorem IsList.pow_two_dvd_normalized (h : IsList A x t) (hl : Lifts A U)
    (ha : Adapted A x I) : 2 ^ k ∣ normalized A I :=
  Saturation.pow_two_dvd_normalized hl.odd_content _ (h.pow_two_dvd_magnitude ha)

/-- The unnormalized valuation bound and the normalized cap bound hold on
the very same choice of labels. -/
theorem IsList.exists_normalized (h : IsList A x t) (hl : Lifts A U) :
    ∃ I, Adapted A x I ∧ normalized A I ≠ 0 ∧ 2 ^ k ∣ normalized A I := by
  obtain ⟨I, ha⟩ := exists_adapted hl.presents x
  exact ⟨I, ha, (normalized_ne_zero_iff _ _).mpr (Int.natAbs_ne_zero.mpr ha.nonsingular),
    h.pow_two_dvd_normalized hl ha⟩

theorem IsList.le_log (h : IsList A x t) (hl : Lifts A U) (hp : Presents A L)
    (hc : AtMost L D) : k ≤ Nat.log 2 D := by
  obtain ⟨I, _, hn, hd⟩ := h.exists_normalized hl
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans (hp.atMost_iff.mp hc I))

theorem Lifts.maxLength_le_log (h : Lifts A U) (hp : Presents A L) (hc : AtMost L D) :
    maxLength A ≤ Nat.log 2 D := by
  obtain ⟨_, _, hl⟩ := exists_longest A
  exact hl.le_log h hp hc

/-- The upper bound for saturated binary reductions at cap `D`. -/
theorem tau_modTwo_le_log (h : AtMost L D) : tau (modTwo L) ≤ Nat.log 2 D := by
  obtain ⟨r, A, hp, hi, he⟩ := exists_simultaneous_presentation L
  have hl : Lifts A (modTwo L) := ⟨hi, he⟩
  exact hl.tau_le.trans (hl.maxLength_le_log hp h)

theorem tau_modTwo_le_log_rho (L : Submodule ℚ (ι → ℚ)) :
    tau (modTwo L) ≤ Nat.log 2 (rho L) :=
  tau_modTwo_le_log (rho_le_iff.mp le_rfl)

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Orthogonal duality of triangular lists

An optimal binary lift determines a rational space. A simultaneous basis
for its rational perpendicular gives a binary lift of the perpendicular
space. The two integer matrices are exactly orthogonal. On disjoint pairs,
the pairings transpose because the lifted words are orthogonal and the
zero-one representatives have disjoint supports. Reversing the order
recovers the same triangular conditions on the dual space.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}

omit [Fintype ι] in
theorem Apart.symm {x y : ι → ZMod 2} (h : Apart x y) : Apart y x :=
  fun e he => not_ne_iff.mp (fun hx => he (h e hx))

omit [Fintype ι] in
private theorem digits_cocycle (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) (e : ι) :
    ((digits t ᵥ* A) e : ZMod 2) = cocycle A t e := by
  simp [cocycle, vecMul, dotProduct]

private theorem four_dvd_cross_sum {x y : ι → ZMod 2} (hd : Apart x y)
    {u v : ι → ℤ} (hu : ∀ e, (u e : ZMod 2) = x e) (hv : ∀ e, (v e : ZMod 2) = y e)
    (ho : u ⬝ᵥ v = 0) : (4 : ℤ) ∣ u ⬝ᵥ digits y + v ⬝ᵥ digits x := by
  have he : digits x ⬝ᵥ digits y = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases hx : x e = 0
    · simp [digits, hx]
    · simp [digits, hd e hx]
  have hm : (4 : ℤ) ∣ (u - digits x) ⬝ᵥ (v - digits y) := by
    apply Finset.dvd_sum
    intro e _
    have hx : (2 : ℤ) ∣ u e - digits x e := by
      have h0 : ((u e - digits x e : ℤ) : ZMod 2) = 0 := by simp [hu]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have hy : (2 : ℤ) ∣ v e - digits y e := by
      have h0 : ((v e - digits y e : ℤ) : ZMod 2) = 0 := by simp [hv]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    exact mul_dvd_mul hx hy
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ho, he, dotProduct_comm (digits x)] at hm
  omega

/-- Testing a cocycle parameter on the opposite lift transposes the pairing. -/
theorem pairing_dual (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A))
    {t : Fin r → ZMod 2} {u : Fin s → ZMod 2} (hd : Apart (cocycle B u) (cocycle A t)) :
    pairing A (cocycle B u) t = pairing B (cocycle A t) u := by
  have hx : cocycle B u ∈ dual (Binary.rowSpace A) := ha ▸ cocycle_mem B u
  have hy : cocycle A t ∈ dual (Binary.rowSpace B) := by
    rw [ha, dual_dual]
    exact cocycle_mem A t
  have he : (digits u ᵥ* B) ⬝ᵥ (digits t ᵥ* A) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho,
      zero_mulVec, dotProduct_zero]
  have hm := four_dvd_cross_sum hd (digits_cocycle B u) (digits_cocycle A t) he
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← twice_halfCycle hy, ← twice_halfCycle hx,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hm
  rw [pairing_eq_lift A _ (cast_digits t), pairing_eq_lift B _ (cast_digits u), ← sub_eq_zero,
    ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem IsList.dual_exists {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}
    (h : IsList A x t) (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    ∃ y : Fin k → ι → ZMod 2, ∃ u, IsList B y u := by
  have he (i : Fin k) : ∃ u, cocycle B u = x i := by
    rw [← mem_rowSpace_iff, ha]
    exact h.cycle i
  choose u hu using he
  have hd (i j : Fin k) (hij : i ≤ j) : Apart (cocycle B (u j.rev)) (cocycle A (t i.rev)) := by
    rw [hu]
    exact h.apart _ _ (Fin.rev_le_rev.mpr hij)
  refine ⟨fun i => cocycle A (t i.rev), fun j => u j.rev, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [ha, dual_dual]
    exact cocycle_mem _ _
  · exact fun i j hij => (hd i j hij).symm
  · intro i
    rw [← pairing_dual ho ha (hd i i le_rfl), hu]
    exact h.diagonal i.rev
  · intro i j hij
    rw [← pairing_dual ho ha (hd i j hij.le), hu]
    exact h.upper _ _ (Fin.rev_lt_rev.mpr hij)

theorem maxLength_dual_le (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    maxLength A ≤ maxLength B := by
  obtain ⟨_, _, h⟩ := exists_longest A
  obtain ⟨_, _, hb⟩ := h.dual_exists ho ha
  exact hb.le_maxLength

theorem tau_dual_le (U : Submodule (ZMod 2) (ι → ZMod 2)) : tau (dual U) ≤ tau U := by
  obtain ⟨r, A, hA, he⟩ := exists_optimal U
  obtain ⟨s, B, hp, hi, hb⟩ := exists_simultaneous_presentation (dual (Cap.rowSpace A))
  have hB : Lifts B (dual U) := by
    refine ⟨hi, ?_⟩
    rw [modTwo_dual, hA.modTwo_eq] at hb
    exact hb
  have ho : B * Aᵀ = 0 := by
    simpa using congrArg Matrix.transpose (hA.presents.orthogonal hp)
  rw [← he]
  apply hB.tau_le.trans
  exact maxLength_dual_le ho (by rw [hB.2, dual_dual, hA.2])

@[simp] theorem tau_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) : tau (dual U) = tau U :=
  le_antisymm (tau_dual_le U) (by simpa using tau_dual_le (dual U))

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Zero triangular length characterizes regularity

In the forward direction use an optimal lift. Its disjoint pairing vanishes,
which excludes all full determinants congruent to two modulo four.
The signed chart criterion then gives a TU representative. This replaces
the argument by successive exchanges of rational bases.
In the reverse direction any TU presentation gives a cap-one rational
lift, so the logarithmic bound forces the minimum list length to vanish.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Lifts.regular_of_zero (h : Lifts A U) (hz : maxLength A = 0) : Regular U := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  rw [← h.2]
  exact regular_of_four_dvd hI (four_dvd_det_of_even hz)

theorem tau_eq_zero_iff : tau U = 0 ↔ Regular U := by
  constructor
  · intro hz
    obtain ⟨_, _, hA, he⟩ := exists_optimal U
    exact hA.regular_of_zero (he.trans hz)
  · intro hu
    obtain ⟨L, hc, rfl⟩ := hu.exists_lift
    exact Nat.eq_zero_of_le_zero (by simpa using tau_modTwo_le_log hc)

@[simp] theorem regular_dual_iff : Regular (dual U) ↔ Regular U := by
  rw [← tau_eq_zero_iff, tau_dual, tau_eq_zero_iff]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # One-row estimates imply a common-label Lipschitz law

Adding generators handles inclusions in the increasing direction.
Duality handles the decreasing direction. The path through the
intersection then costs exactly the sum of the two codimensions.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Binary Module Submodule

variable {ι : Type} [Fintype ι] (f : Submodule (ZMod 2) (ι → ZMod 2) → ℕ)

private theorem increase (hstep : ∀ U v, v ∉ U → f (U ⊔ span (ZMod 2) {v}) ≤ f U + 1)
    (n : ℕ) {U V : Submodule (ZMod 2) (ι → ZMod 2)} (h : U ≤ V)
    (hd : finrank (ZMod 2) V ≤ finrank (ZMod 2) U + n) : f V ≤ f U + n := by
  induction n generalizing U with
  | zero =>
    rw [Nat.add_zero] at hd ⊢
    rw [Submodule.eq_of_le_of_finrank_le h hd]
  | succ n ih =>
    by_cases he : V ≤ U
    · rw [le_antisymm h he]
      exact Nat.le_add_right _ _
    obtain ⟨v, hv, hn⟩ := Set.not_subset.mp he
    have hl : U ⊔ span (ZMod 2) {v} ≤ V :=
      sup_le h ((span_singleton_le_iff_mem v V).mpr hv)
    have heq := finrank_sup_span_singleton (show v ∉ U from hn)
    have hrec := ih hl (by omega)
    have := hstep U v hn
    omega

theorem lipschitz_of_insert
    (hstep : ∀ U v, v ∉ U → f (U ⊔ span (ZMod 2) {v}) ≤ f U + 1)
    (hdual : ∀ U, f (dual U) = f U) (U W : Submodule (ZMod 2) (ι → ZMod 2)) :
    f U ≤ f W + codimSum U W := by
  have h₁ := increase f hstep (deficit U W) (inf_le_left : U ⊓ W ≤ U)
    (by unfold deficit; omega)
  have h₂ := increase f hstep (deficit W U) (dual_antitone (inf_le_right : U ⊓ W ≤ W))
    (by
      have := finrank_add_finrank_dual W
      have := finrank_add_finrank_dual (U ⊓ W)
      rw [deficit, inf_comm W U]
      omega)
  rw [hdual, hdual] at h₂
  unfold codimSum
  omega

end GroupOptimization.DeltaModularIP.Shared.Triangular
