import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-!
# Entry bounds for primitive directions

An adjugate column lifts a primitive direction to a vector of signed
minors. Their common divisor controls the scale of the lift.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.MinorBounds
open Circuits Polyhedra IP Matrix Finset Module

section

open Function Matrix

variable {ι : Type} {r : ℕ} {A : Matrix ι (Fin r) ℤ}
variable {U : Submodule ℝ (ι → ℝ)} {x y : ι → ℝ}

theorem Elementary.separates (hx : Elementary U x) {i : ι} (hi : x i ≠ 0)
    (hy : y ∈ U) (hz : ∀ j, (x j = 0 ∨ j = i) → y j = 0) : y = 0 := by
  by_contra hn
  have hs : support y ⊆ support x := fun j hj he ↦ hj (hz j (.inl he))
  have he := hx.minimal y hy hn hs
  have hyi : i ∈ support y := he.symm ▸ (show i ∈ support x from hi)
  exact hyi (hz i (.inr rfl))

/-- Agreement on basis rows is agreement throughout the entire column space. -/
theorem rows_ext {f : Fin r → ι} (hf : orderedDet A f ≠ 0)
    (hx : x ∈ columns A) (hy : y ∈ columns A) (he : ∀ j, x (f j) = y (f j)) : x = y := by
  have hn : ((realMat A).submatrix f id).det ≠ 0 := by
    rw [← cast_orderedDet]
    exact_mod_cast hf
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact congrArg (realMat A).mulVecLin (mulVec_injective_of_det_ne_zero hn (funext he))

/-- Fixing any nonzero coordinate, we can request that particular row in the basis. -/
theorem adapted [Fintype ι] (ha : Full A) (hx : Elementary (columns A) x)
    {i : ι} (hi : x i ≠ 0) :
    ∃ (f : Fin r → ι) (j : Fin r), orderedDet A f ≠ 0 ∧ f j = i ∧
      ∀ k, k ≠ j → x (f k) = 0 := by
  classical
  let S := {k | x k = 0 ∨ k = i}
  let R := (realMat A).submatrix (Subtype.val : S → ι) id
  have hR : Injective R.mulVec := by
    intro u v he
    apply (mulVec_injective_iff.mpr ha)
    apply sub_eq_zero.mp
    apply hx.separates hi ((columns A).sub_mem ⟨u, rfl⟩ ⟨v, rfl⟩)
    intro j hj
    exact sub_eq_zero.mpr (congrFun he (⟨j,hj⟩ : S))
  obtain ⟨e, he⟩ := (independent_iff_square R).mp (mulVec_injective_iff.mp hR)
  let f := Subtype.val ∘ e
  have hf : orderedDet A f ≠ 0 := by
    intro hz
    apply he
    change ((realMat A).submatrix f id).det = 0
    rw [← cast_orderedDet, hz, Int.cast_zero]
  have exists_j : ∃ j, f j = i := by
    by_contra! h
    apply hx.ne
    apply rows_ext hf hx.mem (Submodule.zero_mem _)
    intro j
    exact (e j).property.resolve_right (h j)
  obtain ⟨j, hj⟩ := exists_j
  refine ⟨f, j, hf, hj, fun k hk ↦ ?_⟩
  exact (e k).property.resolve_right fun e' ↦ hk (injective_of_det hf (e'.trans hj.symm))

/-- The column of the adjugate lifts all one-row replacement minors at once. -/
def cofactor (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) (j : Fin r) : Fin r → ℤ :=
  (A.submatrix f id).adjugate.col j

theorem cofactor_image (A : Matrix ι (Fin r) ℤ)
    (f : Fin r → ι) (j : Fin r) (k : ι) :
    (A *ᵥ cofactor A f j) k = orderedDet A (update f j k) := by
  let B := A.submatrix f id
  have hu : A.submatrix (update f j k) id = B.updateRow j (A k) := by
    ext a b
    by_cases h : a = j <;> simp [B, h]
  rw [orderedDet, hu, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [mulVec, dotProduct, cofactor, B, mul_comm]

theorem cofactor_pivot (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) (j k : Fin r) :
    (A *ᵥ cofactor A f j) (f k) = if k = j then orderedDet A f else 0 := by
  let B := A.submatrix f id
  change (B * B.adjugate) k j = _
  rw [mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

end

section

open Function Matrix Finset

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix ι (Fin r) ℤ}
variable {x : ι → ℝ} {g : ι → ℤ}

omit [Fintype ι] in
theorem cofactor_multiple {f : Fin r → ι} (hf : orderedDet A f ≠ 0)
    {j : Fin r} (hx : x ∈ columns A) (hj : x (f j) ≠ 0) (hz : ∀ k, k ≠ j → x (f k) = 0) :
    realVec (A *ᵥ cofactor A f j) = ((orderedDet A f : ℝ) / x (f j)) • x := by
  apply rows_ext hf _ ((columns A).smul_mem _ hx)
  · intro k
    rw [realVec_apply, cofactor_pivot, Pi.smul_apply, smul_eq_mul]
    by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl, div_mul_cancel₀ _ hj]
    rw [ite_eq_right h, hz k h, mul_zero, Int.cast_zero]
  · rw [realVec_mulVec]
    exact ⟨_, rfl⟩

/-- The lifting statement with exact information about the coordinates. -/
theorem lift_minors (ha : Full A) (hg : Circuit (columns A) g) :
    ∃ (d : Fin r → ℤ) (a : ℝ), 0 < a ∧ realVec (A *ᵥ d) = a • realVec g ∧
      ∀ i, ∃ f, ((A *ᵥ d) i).natAbs = magn A f := by
  obtain ⟨i, hi⟩ := exists_coord hg.elementary.ne
  obtain ⟨f, j, hf, he, hz⟩ := adapted ha hg.elementary hi
  have hj : realVec g (f j) ≠ 0 := he.symm ▸ hi
  let a := (orderedDet A f : ℝ) / realVec g (f j)
  have hn : a ≠ 0 := div_ne_zero (by exact_mod_cast hf) hj
  have hu := cofactor_multiple hf hg.elementary.mem hj hz
  rcases hn.lt_or_gt with h | h
  · refine ⟨-cofactor A f j, -a, neg_pos.mpr h, ?_, fun k ↦ ?_⟩
    · rw [mulVec_neg, neg_smul, show a • realVec g = _ from hu.symm]
      ext k
      simp
    · exact ⟨update f j k, by rw [mulVec_neg, Pi.neg_apply, Int.natAbs_neg, cofactor_image]; rfl⟩
  · exact ⟨cofactor A f j, a, h, hu, fun k ↦ ⟨update f j k, by rw [cofactor_image]; rfl⟩⟩

end

section

open Finset Matrix

variable {ι : Type} [Fintype ι] {U : Submodule ℝ (ι → ℝ)}
variable {g v : ι → ℤ} {a : ℝ}

/-- An integral point on a primitive circuit line has scale equal in
absolute value to its own content. -/
theorem Circuit.content (hg : Circuit U g) (he : realVec v = a • realVec g) (i : ι) :
    (v i).natAbs = (g i).natAbs * univ.gcd (fun j ↦ (v j).natAbs) := by
  have hv (j : ι) : (v j : ℝ) = a * g j := congrFun he j
  have hc (j : ι) : (v i).natAbs * (g j).natAbs = (g i).natAbs * (v j).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul]
    apply congrArg Int.natAbs
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_mul, hv, hv]
    ring
  have hh := Finset.gcd_congr (s₁ := univ) rfl fun j _ ↦ hc j
  simpa only [Finset.gcd_mul_left, normalize_eq, hg.primitive, mul_one] using hh

/-- The primitive circuit bound already follows from a column presentation.
We never need to find equations for the subspace. -/
theorem circuit_of_frame {r : ℕ} {A : Matrix ι (Fin r) ℤ} (ha : Full A)
    (hg : Circuit (columns A) g) (i : ι) : (g i).natAbs ≤ height A := by
  obtain ⟨d, a, ha0, he, hv⟩ := lift_minors ha hg
  let v := A *ᵥ d
  let D := univ.gcd (magn A)
  have hD : D ≠ 0 := content_ne_zero ha.nonzero
  have hd : D ∣ univ.gcd fun j ↦ (v j).natAbs := by
    refine Finset.dvd_gcd fun j _ ↦ ?_
    obtain ⟨f, hf⟩ := hv j
    rw [show (v j).natAbs = magn A f from hf]
    exact gcd_dvd (mem_univ _)
  have hn : v ≠ 0 := by
    intro hz
    have hw : realVec v ≠ 0 := he.symm ▸ smul_ne_zero ha0.ne' hg.elementary.ne
    exact hw (realVec_eq_zero.mpr hz)
  have hp : 0 < univ.gcd (fun j ↦ (v j).natAbs) := by
    obtain ⟨j, hj⟩ := exists_coord hn
    exact Nat.pos_of_ne_zero (content_ne_zero ⟨j, Int.natAbs_ne_zero.mpr hj⟩)
  obtain ⟨f, hf⟩ := hv i
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hD)
  calc
    D * (g i).natAbs ≤ univ.gcd (fun j ↦ (v j).natAbs) * (g i).natAbs :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hd)
    _ = (v i).natAbs := by rw [mul_comm, hg.content he]
    _ = magn A f := hf
    _ ≤ D * height A := entry_le _ _

end

theorem dual_bound {n : ℕ} {U : Submodule ℝ (Vec ℝ n)} (hu : RationalSpace U) :
    μ U = μ (⨅ x : U, LinearMap.ker (dotProductEquiv ℝ (Fin n) x.val)) ∧
    ∀ f, GroupConstrainedIP.Circuit U f → ∀ i, (f i).natAbs ≤ μ U := by
  have eq : (⨅ x : U, LinearMap.ker (dotProductEquiv ℝ (Fin n) x.val)) = orth U := by
    ext x
    rw [Submodule.mem_iInf]
    change (∀ y : U, y.val ⬝ᵥ x = 0) ↔ ∀ y ∈ U, x ⬝ᵥ y = 0
    simp [Subtype.forall,dotProduct_comm x]
  rw [eq]
  obtain ⟨r,A,ha,rfl⟩ := frame (Decomposition.of_columns hu)
  have ho : Decomposition.RepresentsSupports (orth (columns A)) := by
    rw [orth_columns]; exact Decomposition.of_kernel Aᵀ
  obtain ⟨s,B,hb,hs⟩ := frame ho
  rw [ha.mu_eq,← hs,hb.mu_eq]
  refine ⟨orth_height ha hb hs,fun f hf ↦ circuit_of_frame ha ?_⟩
  refine ⟨⟨realVec_eq_zero.not.mpr hf.1,hf.2.1,fun y hy hn ↦ ?_⟩,hf.2.2.1⟩
  rw [support_realVec]
  exact hf.2.2.2 y hn hy

end GroupOptimization.GroupConstrainedIP.MinorBounds
