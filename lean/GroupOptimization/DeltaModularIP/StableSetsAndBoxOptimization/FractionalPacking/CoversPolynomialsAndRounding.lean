import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.CoversPolynomialsAndRoundingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

private theorem coversPolynomialsAndRounding_aux_hull {D : ℕ} {T : Matrix (Fin m) (Fin n) ℤ}
    {F : Matrix (Fin k) (Fin n) ℤ} (h : Admissible D T F) :
    levelPolytope T F = levelHull (wordLevels T F) := by
  have st := splittingAndRounding_aux_stack h
  have fin := (splittingAndRounding_aux_finite T F).image (intVec ℝ)
  have cast (x : Fin n → ℤ) : realMat F *ᵥ intVec ℝ x = intVec ℝ (F *ᵥ x) :=
    (funext ((Int.castRingHom ℝ).map_mulVec F x)).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨ker, hx, hx'⟩, rfl⟩
    apply Shared.Gain.Hull.support fin
    intro c
    obtain ⟨y, bin, ht, le, _⟩ := Shared.Gain.tu_word st.tu st.full x (c ᵥ* realMat F)
      (fun i ↦ ⟨hx i, hx' i⟩) ker
    have mem : F *ᵥ y ∈ wordLevels T F := by
      by_cases hz : y = 0
      · exact .inl (by rw [hz, mulVec_zero])
      exact .inr ⟨y, ⟨bin, ht, hz⟩, rfl⟩
    refine ⟨_, Set.mem_image_of_mem _ mem, ?_⟩
    rw [← cast y, dotProduct_mulVec, dotProduct_mulVec]
    exact le
  · have cv : Convex ℝ (levelPolytope T F) := by
      change Convex ℝ ((realMat F).mulVecLin ''
        ((LinearMap.ker (realMat T).mulVecLin : Set (Fin n → ℝ)) ∩ Set.Icc 0 1))
      exact ((LinearMap.ker (realMat T).mulVecLin).convex.inter (convex_Icc _ _)).linear_image _
    apply convexHull_min _ cv
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with rfl | ⟨z, hz, rfl⟩
    · exact ⟨0, ⟨mulVec_zero _, le_rfl, zero_le_one⟩, by ext; simp [intVec]⟩
    refine ⟨intVec ℝ z, ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩, cast z⟩
    · have e : intVec ℝ (T *ᵥ z) = realMat T *ᵥ intVec ℝ z :=
        funext ((Int.castRingHom ℝ).map_mulVec T z)
      rw [← e, hz.2.1]
      ext; simp [intVec]
    · rcases hz.1 i with hi|hi <;> simp [intVec, hi]
    · rcases hz.1 i with hi|hi <;> simp [intVec, hi]

open Shared.integerPointsInWidePolytopes_aux_Proof
  Shared.interpolationInWideResidueClass_aux_Proof in
private theorem coversPolynomialsAndRounding_aux_columns {D J : ℕ}
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ}
    (h : Admissible D T F) (hj : 0 < J)
    (hw : 2 * (J : ℝ) * flatConstant k ≤ width (levelPolytope T F)) :
    ∃ (W : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → Fin n → ℝ), W.det ≠ 0 ∧
      ∀ i, (realMat T *ᵥ x i = 0 ∧ 0 ≤ x i ∧ x i ≤ 1) ∧
        realMat F *ᵥ x i = (J : ℝ) • intVec ℝ (W.col i) := by
  let R := intVec ℝ '' wordLevels T F
  have fin : R.Finite := (splittingAndRounding_aux_finite T F).image _
  have ne : R.Nonempty := ⟨_, 0, .inl rfl, rfl⟩
  have rat : RationalPoints R := by
    rintro _ ⟨v, _, rfl⟩ i
    exact ⟨v i, by simp [intVec]⟩
  rw [coversPolynomialsAndRounding_aux_hull h] at hw
  have hit := interpolationInWideResidueClass_aux_hit fin ne rat (S := 2) (by decide) hj
    (integerPointsInWidePolytopes_aux_wide fin ne (by simpa [levelHull, R] using hw))
  choose p hp using fun i : Fin k ↦ hit ((J : ℤ) • Pi.single i 1)
  let W : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j ↦ (Pi.single j 1 : Fin k → ℤ) i + 2 * p j i)
  have det : W.det ≠ 0 := by
    have eq : W.map (Int.castRingHom (ZMod 2)) = 1 := by
      ext i j
      simp [W, Pi.single_apply, Matrix.one_apply, show (2 : ZMod 2) = 0 by decide]
    intro zero
    have e := (Int.castRingHom (ZMod 2)).map_det W
    rw [zero, map_zero] at e
    change 0 = (W.map (Int.castRingHom (ZMod 2))).det at e
    rw [eq, det_one] at e
    exact zero_ne_one e
  have mem (i) : (J : ℝ) • intVec ℝ (W.col i) ∈ levelPolytope T F := by
    rw [coversPolynomialsAndRounding_aux_hull h]
    have e : (J : ℝ) • intVec ℝ (W.col i) =
        Shared.Gain.realGain ((J : ℤ) • Pi.single i 1 + ((2 * J : ℕ) : ℤ) • p i) := by
      funext j
      simp only [Pi.smul_apply, W, col_apply, of_apply, intVec, Shared.Gain.realGain,
        Pi.add_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [e]
    exact hp i
  choose x hx he using mem
  exact ⟨W, x, det, fun i ↦ ⟨hx i, he i⟩⟩

section

open MvPolynomial Finset

private def coversPolynomialsAndRounding_aux_form (a : Fin k → ℝ) :
    MvPolynomial (Fin k) ℝ := ∑ i, C (a i) * X i

private theorem coversPolynomialsAndRounding_aux_eval (a z : Fin k → ℝ) :
    eval z (coversPolynomialsAndRounding_aux_form a) = a ⬝ᵥ z := by
  simp [coversPolynomialsAndRounding_aux_form, dotProduct]

private theorem coversPolynomialsAndRounding_aux_degree (a : Fin k → ℝ) :
    (coversPolynomialsAndRounding_aux_form a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem coversPolynomialsAndRounding_aux_subst (p : MvPolynomial (Fin k) ℝ)
    (f : Fin k → MvPolynomial (Fin k) ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (bind₁ f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))

private theorem coversPolynomialsAndRounding_aux_grid
    (W : Matrix (Fin k) (Fin k) ℤ) (hW : W.det ≠ 0)
    (s : ℕ) (hs : 1 ≤ s) (p : MvPolynomial (Fin k) ℝ)
    (ev : ∀ z : Fin k → ℕ, (∀ i, z i ≤ p.totalDegree) →
      eval (intVec ℝ (s • (W *ᵥ fun i ↦ (z i : ℤ)))) p = 0) : p = 0 := by
  let A := realMat W
  let f := fun i ↦ coversPolynomialsAndRounding_aux_form ((s : ℝ) • A i)
  have value (x : Fin k → ℝ) :
      eval x (bind₁ f p) = eval ((s : ℝ) • (A *ᵥ x)) p := by
    have eq : (fun i ↦ eval x (f i)) = (s : ℝ) • (A *ᵥ x) := by
      funext i
      unfold f
      rw [coversPolynomialsAndRounding_aux_eval, smul_dotProduct]
      rfl
    rw [← eq]
    exact eval₂Hom_bind₁ (RingHom.id ℝ) x f p
  have zero : bind₁ f p = 0 := by
    let S : Finset ℝ := (Finset.range (p.totalDegree + 1)).image Nat.cast
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ S)
    · intro i
      have card : S.card = p.totalDegree + 1 := by
        unfold S
        rw [card_image_of_injective _ Nat.cast_injective, card_range]
      rw [card]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans
        (coversPolynomialsAndRounding_aux_subst p f fun i ↦ coversPolynomialsAndRounding_aux_degree _))
    · intro x hx
      choose z hz he using fun i ↦ mem_image.mp (hx i)
      have hx' : x = fun i ↦ (z i : ℝ) := (_root_.funext he).symm
      have mul : A *ᵥ x = intVec ℝ (W *ᵥ fun i ↦ (z i : ℤ)) := by
        have eq : x = intVec ℝ (fun i ↦ (z i : ℤ)) := by
          funext i
          simp [hx', intVec]
        rw [eq]
        exact (_root_.funext ((Int.castRingHom ℝ).map_mulVec W (fun i ↦ (z i : ℤ)))).symm
      have sm (v : Fin k → ℤ) : (s : ℝ) • intVec ℝ v = intVec ℝ (s • v) := by
        funext i
        simp [intVec]
      rw [value, mul, sm]
      exact ev z (fun i ↦ Nat.le_of_lt_succ (mem_range.mp (hz i)))
  have surj : Function.Surjective A.mulVec := by
    rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (W.map (fun z ↦ (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hW
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, hx⟩ := surj ((s : ℝ)⁻¹ • y)
  have h := value x
  rw [zero, map_zero, hx, smul_inv_smul₀ (by positivity : (s : ℝ) ≠ 0)] at h
  exact h.symm.trans (map_zero _).symm

private theorem coversPolynomialsAndRounding_aux_cover {D : ℕ} (poly : PolynomialBound k D) :
    CoverBound k D := by
  intro ϑ hϑ h d _
  obtain ⟨w, bound⟩ := poly ϑ hϑ h
  refine ⟨|w| * d, ?_⟩
  rintro r n m T F hr hk adm margin ⟨a, b, ha, cover⟩
  let f := fun i ↦ coversPolynomialsAndRounding_aux_form (a i) + C (-b i)
  let p := ∏ i, f i
  have zero (x) (hx : x ∈ wordLevels T F) : eval (intVec ℝ x) p = 0 := by
    obtain ⟨i, hi⟩ := cover x hx
    unfold p
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) (by simp [f, coversPolynomialsAndRounding_aux_eval, hi])
  have nonzero : p ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _ he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ha i)
    have v (x) := congrArg (eval x) he
    have v0 := v 0
    have v1 := v (Pi.single j 1)
    simp only [f, map_add, coversPolynomialsAndRounding_aux_eval, eval_C, map_zero,
      dotProduct_zero, zero_add, neg_eq_zero] at v0 v1
    simp [v0, dotProduct, Pi.single_apply] at v1
    exact hj v1
  have low : 1 ≤ p.totalDegree := by
    by_contra! bad
    have eq := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)
    have e := zero 0 (.inl rfl)
    rw [eq, eval_C] at e
    exact nonzero (eq.trans (by rw [e, map_zero]))
  have high : p.totalDegree ≤ d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have step (i) : (f i).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (coversPolynomialsAndRounding_aux_degree _) (by simp))
    simpa using sum_le_sum (s := univ) (fun i _ ↦ step i)
  exact (bound T F hr hk adm margin p nonzero low zero).trans
    (mul_le_mul (le_abs_self _) (by exact_mod_cast high) (by positivity) (abs_nonneg _))

end

private theorem coversPolynomialsAndRounding_aux_attain
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ}
    {ρ : ℝ} {s J d : ℕ} (round : Rounding T F ρ s)
    {W : Matrix (Fin k) (Fin k) ℤ} {x : Fin k → Fin n → ℝ}
    (hx : ∀ i, (realMat T *ᵥ x i = 0 ∧ 0 ≤ x i ∧ x i ≤ 1) ∧
      realMat F *ᵥ x i = (J : ℝ) • intVec ℝ (W.col i))
    (hj : 0 < J) (small : (k : ℝ) * (s * (d : ℝ)) ≤ ρ * J)
    (z : Fin k → ℕ) (hz : ∀ i, z i ≤ d) :
    s • (W *ᵥ fun i ↦ (z i : ℤ)) ∈ wordLevels T F := by
  let a (i) := (s : ℝ) * z i / J
  let y := ∑ i, a i • x i
  have pos : (0 : ℝ) < J := by exact_mod_cast hj
  have ker : realMat T *ᵥ y = 0 := by
    unfold y
    rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [mulVec_smul, (hx i).1.1, smul_zero]
  have box (j) : 0 ≤ y j ∧ y j ≤ ρ := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have nn (i) : 0 ≤ a i := by unfold a; positivity
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (nn i) ((hx i).1.2.1 j), ?_⟩
    calc
      _ ≤ ∑ _i : Fin k, (s : ℝ) * d / J := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (mul_le_of_le_one_right (nn i) ((hx i).1.2.2 j)).trans ?_
        unfold a
        gcongr
        exact hz i
      _ = k * (s * (d : ℝ)) / J := by simp [mul_div_assoc]
      _ ≤ ρ := (div_le_iff₀ pos).mpr small
  apply round y ker box
  unfold y
  rw [mulVec_sum]
  funext j
  simp only [Finset.sum_apply, mulVec_smul, fun i ↦ (hx i).2, Pi.smul_apply, smul_eq_mul,
    intVec, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((s : ℝ) * z i / J) * (J * (W j i : ℝ)) = _
  field_simp

open Shared.integerPointsInWidePolytopes_aux_Proof in
private theorem coversPolynomialsAndRounding_aux_polynomial {D : ℕ} (round : UniformRounding k D) :
    PolynomialBound k D := by
  obtain ⟨ρ, s, hρ, hs, lift⟩ := round
  obtain ⟨M, hm⟩ := exists_nat_gt (1 / ρ)
  have mp : 0 < M := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / ρ) hm)
  have ms : 1 ≤ ρ * M := (div_lt_iff₀' hρ).mp hm |>.le
  intro _ _ _
  refine ⟨2 * (M : ℝ) * s * k * flatConstant k, ?_⟩
  intro r n m T F hr hrk adm _ p ne degree vanish
  let d := p.totalDegree
  let J := M * s * r * d
  have dp : 0 < d := degree
  have jp : 0 < J := by unfold J; positivity
  by_contra! wide
  have threshold : 2 * (J : ℝ) * flatConstant r ≤ width (levelPolytope T F) := by
    have fn : 0 ≤ flatConstant r := by
      unfold flatConstant
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)
    have fm : flatConstant r ≤ flatConstant k := by
      unfold flatConstant
      gcongr
      norm_num
    refine le_trans ?_ wide.le
    change _ ≤ 2 * (M : ℝ) * s * k * flatConstant k * d
    unfold J
    push_cast
    calc
      _ ≤ 2 * ((M : ℝ) * s * k * d) * flatConstant k := by gcongr
      _ = _ := by ring
  obtain ⟨W, x, det, hx⟩ := coversPolynomialsAndRounding_aux_columns adm jp threshold
  have small : (r : ℝ) * (s * (d : ℝ)) ≤ ρ * J := by
    unfold J
    push_cast
    calc
      _ ≤ (ρ * M) * (r * (s * (d : ℝ))) := le_mul_of_one_le_left (by positivity) ms
      _ = _ := by ring
  apply ne
  apply coversPolynomialsAndRounding_aux_grid W det s hs
  intro z hz
  exact vanish _ (coversPolynomialsAndRounding_aux_attain (lift T F hr hrk adm) hx jp small z hz)

/-- Theorem 17.10 (Covers, polynomials and rounding). The three uniform assertions
for ranks 1 through k are equivalent. Any one gives a common splitting bound
for the same minor bound with k + 1 extra rows. -/
theorem coversPolynomialsAndRounding (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    (CoverBound k D ↔ PolynomialBound k D) ∧ (PolynomialBound k D ↔ UniformRounding k D) ∧
    (UniformRounding k D → ∃ B : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
      (F : Matrix (Fin (k + 1)) (Fin n) ℤ), Admissible D T F → SplittingBound (kerZ T) F B) := by
  have round := splittingAndRounding_aux_round k D hD
  refine ⟨⟨fun _ ↦ coversPolynomialsAndRounding_aux_polynomial round,
    coversPolynomialsAndRounding_aux_cover⟩, ⟨fun _ ↦ round,
    coversPolynomialsAndRounding_aux_polynomial⟩, fun _ ↦ ?_⟩
  obtain ⟨B, _, split⟩ := splittingAndRounding_aux_uniform (k+1) D hD
  exact ⟨B, split⟩

end GroupOptimization.DeltaModularIP.StableBox
end
