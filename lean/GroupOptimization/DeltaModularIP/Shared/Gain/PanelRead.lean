import GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity
import GroupOptimization.DeltaModularIP.Shared.Intersection.Integral
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBound
import GroupOptimization.Minimization.AppendArrays
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import TrimodularIP.Representatives.Lattice
import TrimodularIP.Toolkit.Circuit

/-! # Pivot columns and row span of a scaled chart -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Submodule

variable {J E : Type} [Fintype J]

private theorem span_mul_le (L : Matrix J J ℚ) (M : Matrix J E ℚ) :
    span ℚ (Set.range (L * M).row) ≤ span ℚ (Set.range M.row) := by
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  have he : (L * M).row i = ∑ j, L i j • M.row j := by
    funext e
    simp only [row_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self j))

variable [DecidableEq J]

theorem chart_span (M : Matrix J E ℚ) (B : Matrix J J ℚ) (h : B.det ≠ 0)
    {c : ℚ} (hc : c ≠ 0) :
    span ℚ (Set.range (c • (B⁻¹ * M)).row) = span ℚ (Set.range M.row) := by
  apply le_antisymm
  · rw [← Matrix.smul_mul]
    exact span_mul_le _ _
  · have hs := span_mul_le (c⁻¹ • B) (c • (B⁻¹ * M))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h), Matrix.one_mul,
      inv_smul_smul₀ hc] at hs
    exact hs

theorem chart_pivot (M : Matrix J E ℚ) (I : J → E) (h : (M.submatrix id I).det ≠ 0)
    {P : Matrix J E ℤ} {d : ℕ}
    (hP : P.map (Int.castRingHom ℚ) = (d : ℚ) • ((M.submatrix id I)⁻¹ * M)) :
    P.submatrix id I = (d : ℤ) • 1 := by
  apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
  change (P.submatrix id I).map (Int.castRingHom ℚ) = _
  rw [← submatrix_map, hP]
  change (d : ℚ) • ((M.submatrix id I)⁻¹ * M.submatrix id I) = _
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_natCast, Matrix.one_apply, apply_ite Int.cast, Int.cast_one,
    Int.cast_zero]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Compress the two row spaces after restriction

The scaled chart construction used for the pricing algorithm also
supplies a full-rank stack for the induction on the gain rank.
Using a factorial scale permits a larger cap in the lower-rank problem.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap

/-- Restrict a stack, remove row dependencies and use a bounded chart.
Only the two row spaces of the restriction must be preserved. -/
theorem compressedStack :
    open Finset in
    ∀ {N h r a d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      T.IsTotallyUnimodular → Cap.rho (Cap.rowSpace T ⊔ Cap.rowSpace W) ≤ d →
      finrank ℚ ↥(Cap.rowSpace T ⊔ Cap.rowSpace W) - finrank ℚ ↥(Cap.rowSpace T) ≤ a →
      ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ),
        s ≤ a ∧ BoundedStack U V (roundCap a d) ∧ Cap.rowSpace U = Cap.rowSpace T ∧
          Cap.rowSpace U ⊔ Cap.rowSpace V = Cap.rowSpace T ⊔ Cap.rowSpace W := by
  intro N h r a d T W tu cap dim
  obtain ⟨t,f,ht⟩ := exists_presentation_submatrix T
  let U := T.submatrix f id
  have u : Presents U (rowSpace T) := ht
  have usub : rowSpace U ≤ rowSpace T ⊔ rowSpace W := u.2.le.trans le_sup_left
  obtain ⟨K,hK⟩ := exists_presentation (rowSpace T ⊔ rowSpace W)
  have lim : AtMost (rowSpace K) d := rho_le_iff.mp (by rw [hK.2]; exact cap)
  let P := Normal.matrix d hK.1
  have hp : rowSpace P = rowSpace T ⊔ rowSpace W :=
    (Normal.presentation hK.1 lim).2.trans hK.2
  have pivot : P.submatrix id (Normal.cols hK.1) = (d.factorial : ℤ) • 1 :=
    chart_pivot (overQ K) _ (isUnit_iff_ne_zero.mp (Normal.unit hK.1))
      (Normal.matrix_cast hK.1 lim)
  have add := Complement.correct U P u.1
  have sub : rowSpace U ≤ rowSpace P := by rw [hp]; exact usub
  have eq := add.span.trans ((sup_eq_right.mpr sub).trans hp)
  have ut := tu.submatrix f id
  obtain ⟨nonzero,bound⟩ := stackedBound (C := d) U P _ _ ut sub (Nat.factorial_pos d) pivot
    (by rw [hp]; exact cap) add
  have dim' := (show Presents (stack U (Complement.extra U P)) (rowSpace T ⊔ rowSpace W) from ⟨add.full,eq⟩).dim
  have size : (Complement.added (Complement.retained U P)).card ≤ a := by
    rw [dim',u.dim] at dim
    omega
  refine ⟨_,_,U,_,size,⟨ut,u.1,nonzero,?_⟩,u.2,(Complement.stack_space _ _).symm.trans eq⟩
  exact fun I ↦ (bound I).trans (Nat.mul_le_mul_left d
    (Nat.pow_le_pow_right (Nat.factorial_pos d) size))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Bounding a primitive circuit evaluation by a single enlarged minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.CircuitGain

open Matrix GroupConstrainedIP MinorBounds RowBound

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {q : Fin N → ℤ}

/-- Paper II tests minimality against the support of the integer vector.
Real inclusion does not change that support. -/
theorem kernel_circuit (hq : Circuits.Circuit (Circuits.null T) q) :
    GroupConstrainedIP.Circuit (kernel T) q := by
  refine ⟨Circuits.realVec_eq_zero.not.mp hq.elementary.ne,
    hq.elementary.mem, hq.primitive, fun y hn hy ↦ ?_⟩
  rw [← Circuits.support_realVec q]
  exact hq.elementary.minimal y hy hn

theorem full (ht : LinearIndependent ℚ (overQ T).row) : Full Tᵀ := by
  have hp : Cap.Presents T (Cap.rowSpace T) := ⟨ht, rfl⟩
  obtain ⟨K, hk⟩ := hp.exists_ne_zero
  rw [Cap.magnitude_eq_magn] at hk
  exact full_iff.mpr ⟨K, Int.natAbs_ne_zero.mp hk⟩

/-- The adapted basis contains the support except for one index.
Primitivity bounds the omitted coordinate by the basis determinant,
so cancellation is valid even for a non-unimodular basis. -/
theorem evaluation (ht : LinearIndependent ℚ (overQ T).row)
    (hq : Circuits.Circuit (Circuits.null T) q) (w : Fin N → ℤ) :
    ∃ J, (w ⬝ᵥ q).natAbs ≤ magn (prepend Tᵀ w) J := by
  have hf := full ht
  have hc : GroupConstrainedIP.Circuit (kernel Tᵀᵀ) q := kernel_circuit hq
  obtain ⟨K, j, hk, _, hs⟩ := adapted_support hf hc
  have hp : 0 < magn Tᵀ K := Int.natAbs_pos.mpr hk
  have hj : (q j).natAbs ≤ magn Tᵀ K :=
    (Nat.le_mul_of_pos_left _ (content_pos hf)).trans
      (Nat.le_of_dvd hp (scale_divides hk hc hs))
  have he := congrArg Int.natAbs (expand_on_support hk (mem_null.mp hc.2.1) hs w)
  rw [Int.natAbs_mul, Int.natAbs_mul, mul_comm _ (q j).natAbs] at he
  exact ⟨Fin.cons j K, Nat.le_of_mul_le_mul_left
    (he.trans_le (Nat.mul_le_mul_right _ hj)) hp⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.CircuitGain

/-! # Reading the enlarged determinant in the original row order -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupConstrainedIP MinorBounds RowBound

namespace CircuitGain

variable {N h d : ℕ}

/-- The expansion places the new row first. The pricing input places it last. -/
private def order (h : ℕ) : Fin h ⊕ Fin 1 ≃ Fin (h + 1) where
  toFun := Sum.elim Fin.succ (fun _ ↦ 0)
  invFun := Fin.cons (.inr 0) Sum.inl
  left_inv := by
    rintro (i | i)
    · simp
    · simp [Subsingleton.elim i 0]
  right_inv := by
    intro i
    cases i using Fin.cases <;> simp

theorem minor (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ)
    (J : Fin (h + 1) → Fin N) :
    magn (prepend Tᵀ (W 0)) J =
      ((fromRows T W).submatrix id (J ∘ order h)).det.natAbs := by
  let A := (prepend Tᵀ (W 0)).submatrix J id
  have he : Aᵀ.submatrix (order h) (order h) = (fromRows T W).submatrix id (J ∘ order h) := by
    ext i j
    cases i with
    | inl i => exact prepend_col Tᵀ (W 0) _ i
    | inr i => rw [Subsingleton.elim i 0]; rfl
  change A.det.natAbs = _
  rw [← det_transpose A, ← det_submatrix_equiv_self (order h), he]

/-- The determinant estimate itself needs only independent rows.
Total unimodularity is useful later for conformal steps in a unit box. -/
theorem bound (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ)
    (ht : LinearIndependent ℚ (overQ T).row)
    (hd : ∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d)
    (q : Fin N → ℤ) (hq : Circuits.Circuit (Circuits.null T) q) :
    |W 0 ⬝ᵥ q| ≤ (d : ℤ) := by
  obtain ⟨J, hj⟩ := evaluation ht hq (W 0)
  rw [minor T W J] at hj
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact hj.trans (hd _)

end CircuitGain

/-- Bounding circuit evaluations needs no total unimodularity. -/
theorem circuitGainBound :
    ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
      LinearIndependent ℚ (overQ T).row →
      (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d) →
      ∀ q, Circuits.Circuit (Circuits.null T) q → |W 0 ⬝ᵥ q| ≤ (d : ℤ) := by
  intro N h d T W
  exact CircuitGain.bound T W

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Conformal splitting with a single gain

Strip off a small positive increment only when the remaining gain
would be strictly positive. Once the gain is within the bound, take
the entire remainder, including any part invisible to the gain row.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {w : Fin N → ℤ}

private theorem positive (step : SmallStep T w d)
    (u : Fin N → ℤ) (hu : T *ᵥ u = 0) (hp : 0 < w ⬝ᵥ u) :
    ∃ (k : ℕ) (v : Fin k → Fin N → ℤ), ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ 0 < w ⬝ᵥ v i ∧ w ⬝ᵥ v i ≤ (d : ℤ) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0) := by
  induction hn : (w ⬝ᵥ u).toNat using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hh : w ⬝ᵥ u ≤ (d : ℤ)
    · exact ⟨1,fun _ ↦ u,by simp,fun _ ↦ ⟨hu,hp,hh,fun _ ↦ ⟨id,id⟩⟩⟩
    obtain ⟨a,ha,hpos,hbound,box⟩ := step u hu hp
    have ker : T *ᵥ (u - a) = 0 := by rw [mulVec_sub,hu,ha,sub_zero]
    have gain : w ⬝ᵥ (u - a) = w ⬝ᵥ u - w ⬝ᵥ a := dotProduct_sub ..
    have smaller : (w ⬝ᵥ (u - a)).toNat < n := by omega
    obtain ⟨k,v,hs,hv⟩ := ih _ smaller (u - a) ker (by omega) rfl
    refine ⟨k+1,Fin.cons a v,?_,?_⟩
    · simp [Fin.sum_univ_succ,hs]
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      refine ⟨ha,hpos,hbound,fun j ↦ ?_⟩
      have := box j
      omega
    | succ i =>
      simp only [Fin.cons_succ]
      obtain ⟨ht,hg,hb,sign⟩ := hv i
      refine ⟨ht,hg,hb,fun j ↦ ?_⟩
      have := box j
      have signs := sign j
      rw [Pi.sub_apply] at signs
      exact ⟨fun _ ↦ signs.1 (by omega),fun _ ↦ signs.2 (by omega)⟩

theorem scalarSplitting :
    ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
      SmallStep T (W 0) d → Splits T W d := by
  intro N h d T W step u hu hn
  have nz : W 0 ⬝ᵥ u ≠ 0 := by
    intro he
    apply hn
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  rcases lt_or_gt_of_ne nz with neg | pos
  · have hT : T *ᵥ (-u) = 0 := by rw [mulVec_neg,hu,neg_zero]
    have hp : 0 < W 0 ⬝ᵥ (-u) := by rw [dotProduct_neg]; omega
    obtain ⟨k,v,hs,hv⟩ := positive step (-u) hT hp
    refine ⟨fun _ ↦ -1,fun _ ↦ -1,k,fun i ↦ -v i,fun i ↦ (W 0 ⬝ᵥ v i).toNat,
      by simp [dotProduct],by simp [hs],fun i ↦ ?_⟩
    obtain ⟨ht,hg,hb,sign⟩ := hv i
    refine ⟨by rw [mulVec_neg,ht,neg_zero],?_,by dsimp only; omega,fun j ↦ ?_⟩
    · funext j
      rw [Subsingleton.elim j 0,mulVec_neg,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
        Int.toNat_of_nonneg hg.le,mul_neg_one]
      rfl
    · have h := sign j
      simp only [Pi.neg_apply] at h ⊢
      exact ⟨fun _ ↦ neg_nonneg.mpr (h.2 (by omega)),fun _ ↦ neg_nonpos.mpr (h.1 (by omega))⟩
  · obtain ⟨k,v,hs,hv⟩ := positive step u hu pos
    refine ⟨fun _ ↦ 1,fun _ ↦ 1,k,v,fun i ↦ (W 0 ⬝ᵥ v i).toNat,by simp [dotProduct],hs,
      fun i ↦ ?_⟩
    obtain ⟨ht,hg,hb,sign⟩ := hv i
    refine ⟨ht,?_,by dsimp only; omega,sign⟩
    funext j
    rw [Subsingleton.elim j 0,Pi.smul_apply,smul_eq_mul,Int.toNat_of_nonneg hg.le,mul_one]
    rfl

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Transporting kernel constraints along rational row inclusions

The rational rows annihilating a fixed real vector form a rational
subspace. A joint row span is contained in this subspace exactly when
both blocks annihilate the vector.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h t k : ℕ}

private def nullRows (x : Fin N → ℝ) : Submodule ℚ (Fin N → ℚ) where
  carrier := {y | (fun j ↦ (y j : ℝ)) ⬝ᵥ x = 0}
  zero_mem' := by simp [dotProduct]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,Pi.add_apply,Rat.cast_add,dotProduct,add_mul,
      Finset.sum_add_distrib] at ha hb ⊢
    rw [ha,hb,add_zero]
  smul_mem' := by
    intro c y hy
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,dotProduct,
      mul_assoc,← Finset.mul_sum] at hy ⊢
    rw [hy,mul_zero]

private theorem nullRows_iff {A : Matrix (Fin h) (Fin N) ℤ} {x : Fin N → ℝ} :
    Cap.rowSpace A ≤ nullRows x ↔ realMatrix A *ᵥ x = 0 := by
  have row (i : Fin h) : (overQ A).row i ∈ nullRows x ↔ (realMatrix A *ᵥ x) i = 0 := by
    change (fun j ↦ ((A i j : ℚ) : ℝ)) ⬝ᵥ x = 0 ↔ (fun j ↦ (A i j : ℝ)) ⬝ᵥ x = 0
    simp
  constructor
  · intro le
    exact funext fun i ↦ (row i).mp (le (Submodule.subset_span ⟨i,rfl⟩))
  intro eq
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (row i).mpr (congrFun eq i)

theorem real_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ} {B : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B) {x : Fin N → ℝ}
    (zero : realMatrix B *ᵥ x = 0) : realMatrix A *ᵥ x = 0 :=
  nullRows_iff.mp (h.trans (nullRows_iff.mpr zero))

theorem combined_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} {C : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B ⊔ Cap.rowSpace C) {x : Fin N → ℝ}
    (top : realMatrix B *ᵥ x = 0) (bottom : realMatrix C *ᵥ x = 0) :
    realMatrix A *ᵥ x = 0 :=
  nullRows_iff.mp (h.trans (sup_le (nullRows_iff.mpr top) (nullRows_iff.mpr bottom)))

private theorem cast_kernel {A : Matrix (Fin h) (Fin N) ℤ} {x : Fin N → ℤ} :
    realMatrix A *ᵥ realGain x = 0 ↔ A *ᵥ x = 0 := by
  have cast : realMatrix A *ᵥ realGain x = realGain (A *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec A x i).symm
  rw [cast]
  simp [realGain,funext_iff]

theorem int_combined_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} {C : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B ⊔ Cap.rowSpace C) {x : Fin N → ℤ}
    (top : B *ᵥ x = 0) (bottom : C *ᵥ x = 0) : A *ᵥ x = 0 :=
  cast_kernel.mp (combined_kernel_mono h (cast_kernel.mpr top) (cast_kernel.mpr bottom))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Using a lower-rank solver after changing the equations

An integral preimage at scale L ensures every new gain row has the
required divisibility. Equality of the combined row spaces transfers
the result back without having to invert the change on the gain rows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap

def Rounds (a d : ℕ) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → BoundedStack T W d →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
      (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
      realMatrix W *ᵥ x = (L : ℝ) • realGain p →
      ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

theorem real_image {N h : ℕ} (A : Matrix (Fin h) (Fin N) ℤ) (z : Fin N → ℤ) :
    realMatrix A *ᵥ realGain z = realGain (A *ᵥ z) :=
  funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec A z i).symm

theorem Rounds.transfer {N h r a d L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (solve : Rounds a (roundCap a d) ε L)
    (tu : T.IsTotallyUnimodular) (cap : rho (rowSpace T ⊔ rowSpace W) ≤ d)
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ a)
    (x : Fin N → ℝ) (z : Fin N → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε)
    (ht : realMatrix T *ᵥ x = 0) (hz : T *ᵥ z = 0)
    (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z)) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = (L : ℤ) • (W *ᵥ z) := by
  obtain ⟨t,s,U,V,hs,stack,top,both⟩ := compressedStack T W tu cap rank
  let v := x - (L : ℝ) • realGain z
  have te : realMatrix T *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub,mulVec_smul,real_image,hz,ht]
    ext
    simp [realGain]
  have we : realMatrix W *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub,mulVec_smul,real_image,hw,sub_self]
  have ve := combined_kernel_mono (le_sup_right.trans both.le) te we
  unfold v at ve
  rw [mulVec_sub,mulVec_smul,real_image,sub_eq_zero] at ve
  obtain ⟨y,hy,hu,hv⟩ := solve U V hs stack x (V *ᵥ z) box (real_kernel_mono top.le ht) ve
  have tv : T *ᵥ y = 0 := by
    exact int_combined_kernel_mono (top.ge.trans (show rowSpace U ≤ rowSpace U ⊔ rowSpace U from le_sup_left)) hu hu
  have uz := int_combined_kernel_mono (top.le.trans (show rowSpace T ≤ rowSpace T ⊔ rowSpace T from le_sup_left)) hz hz
  have du : U *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub,mulVec_smul,hu,uz,smul_zero,sub_zero]
  have dv : V *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub,mulVec_smul,hv,sub_self]
  have wy := int_combined_kernel_mono (le_sup_right.trans both.ge) du dv
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at wy
  exact ⟨y,hy,tv,wy⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Rounding an arbitrary real kernel vector of a TU matrix

Subtract the coordinatewise floor to obtain a unit box with an integral
right side. Restricting the correction to the free coordinates leaves
every integer coordinate unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- A real kernel vector rounds to an integral kernel vector with strict
error less than one in each coordinate. -/
theorem round_kernel {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x : Fin N → ℝ) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, T *ᵥ y = 0 ∧ ∀ i, |x i - (y i : ℝ)| < 1 := by
  let f := fun i ↦ ⌊x i⌋
  let r := x - realGain f
  have bounds (i) : 0 ≤ r i ∧ r i < 1 :=
    ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  have supp : On (free r) r := by
    intro i hi
    by_contra hn
    exact hi (mem_free.mpr ⟨lt_of_le_of_ne (bounds i).1 (Ne.symm hn), (bounds i).2⟩)
  have rhs : realMatrix T *ᵥ r = realGain (-(T *ᵥ f)) := by
    unfold r
    rw [mulVec_sub, ht, zero_sub, real_image]
    ext
    simp [realGain]
  obtain ⟨u, hu, box, he, _, den⟩ := basicBox T (.of_tu tu full) (free r) ∅ r (-(T *ᵥ f))
    supp (fun i ↦ ⟨(bounds i).1, (bounds i).2.le⟩) rhs
  have ints : ∀ i, ∃ z : ℤ, u i = z := by simpa using den
  choose z hz using ints
  refine ⟨f + z, ?_, fun i ↦ ?_⟩
  · rw [show u = realGain z from funext hz, real_image] at he
    have eq : T *ᵥ z = -(T *ᵥ f) :=
      funext fun j ↦ Int.cast_injective (α := ℝ) (congrFun he j)
    rw [mulVec_add, eq, add_neg_cancel]
  · rw [Pi.add_apply, Int.cast_add, ← hz i, ← sub_sub]
    change |r i - u i| < 1
    by_cases hi : i ∈ free r
    · rw [abs_lt]
      constructor <;> linarith [mem_free.mp hi, box i]
    simp [supp i hi, hu i hi]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Lifting a positive circuit through a coupled kernel

Scale a lift to make one auxiliary coordinate have absolute value one.
TU rounding then keeps the lift nonzero. Its projection is a subword
of the original circuit, so minimality and faithfulness recover the lift.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n}

/-- Strict rounding error preserves zeros and sends the unit interval
to a binary value. -/
private theorem round_bit {v : ℝ} {a : ℤ} (lo : 0 ≤ v) (hi : v ≤ 1)
    (near : |v - (a : ℝ)| < 1) : (a = 0 ∨ a = 1) ∧ (v = 0 → a = 0) := by
  rw [abs_lt] at near
  have lower : -1 < a := by exact_mod_cast (show -1 < (a : ℝ) by linarith)
  have upper : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
  refine ⟨by omega, fun hv ↦ ?_⟩
  have : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  omega

/-- A nonzero rounded lift of a contracted circuit has the original
projection, since the positive support cannot shrink. -/
private theorem projection (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T univ x) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {z : Fin n → ℤ} (hz : realMatrix E *ᵥ realGain z = 0) (nz : realGain z ≠ 0)
    (near : ∀ i, |t * (x i : ℝ) - (z (π i) : ℝ)| < 1) :
    realGain z ∘ π = realGain x := by
  have bit (i) : (z (π i) = 0 ∨ z (π i) = 1) ∧ (x i = 0 → z (π i) = 0) := by
    have box : 0 ≤ t * (x i : ℝ) ∧ t * (x i : ℝ) ≤ 1 := by
      rcases hx.1.2.1 i with h | h <;> simp [h, ht, ht']
    obtain ⟨bin, pin⟩ := round_bit box.1 box.2 (near i)
    exact ⟨bin, fun h ↦ pin (by simp [h])⟩
  have pos (i) : 0 ≤ (realGain z ∘ π) i := by
    rcases (bit i).1 with h | h <;> simp [realGain, h]
  have zeros (i) (hi : x i = 0) : (realGain z ∘ π) i = 0 := by
    simp [realGain, (bit i).2 hi]
  have back := hx.2 _ pos (fun h ↦ nz (c.faithful _ hz h)) (c.down _ hz) zeros
  funext i
  rcases (bit i).1 with h | h
  · have hi := back i (by simp [realGain, h])
    simp [realGain, h, hi]
  · have hi := (hx.1.2.1 i).resolve_left (fun he ↦ zero_ne_one (((bit i).2 he).symm.trans h))
    simp [realGain, h, hi]

/-- The unique lift of a positive circuit has absolute value at most
one on every coordinate, including those outside the projection. -/
theorem Coupled.circuit (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T univ x) :
    ∃ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 ∧ y ∘ π = realGain x ∧ ∀ i, |y i| ≤ 1 := by
  have ker : realMatrix T *ᵥ realGain x = 0 := by
    rw [real_image, hx.1.2.2.1]
    ext
    simp [realGain]
  obtain ⟨y, hy, lift⟩ := c.up _ ker
  refine ⟨y, hy, lift, fun i ↦ ?_⟩
  by_contra! big
  let t := |y i|⁻¹
  have hp : 0 < |y i| := zero_lt_one.trans big
  have ht : 0 < t := inv_pos.mpr hp
  have small : t ≤ 1 := (inv_le_one_of_one_le₀ big.le)
  have unit : |(t • y) i| = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, inv_mul_cancel₀ hp.ne']
  obtain ⟨z, hz, near⟩ := round_kernel c.tu c.full (t • y) (by rw [mulVec_smul, hy, smul_zero])
  have realKer : realMatrix E *ᵥ realGain z = 0 := by
    rw [real_image, hz]
    ext
    simp [realGain]
  have nz : realGain z ≠ 0 := by
    intro eq
    have hi : (z i : ℝ) = 0 := congrFun eq i
    have close := near i
    rw [hi, sub_zero, unit] at close
    exact lt_irrefl _ close
  have proj := projection c hx ht.le small realKer nz (fun j ↦ by
    have hj : y (π j) = (x j : ℝ) := congrFun lift j
    simpa [hj] using near (π j))
  have eq : y = realGain z := by
    apply sub_eq_zero.mp
    apply c.faithful
    · rw [mulVec_sub, hy, realKer, sub_self]
    · change y ∘ π - realGain z ∘ π = 0
      rw [lift, proj, sub_self]
  have upper : |(z i : ℝ)| < 2 := by
    linarith [abs_sub_abs_le_abs_sub (z i : ℝ) ((t • y) i),
      abs_sub_comm ((t • y) i) (z i : ℝ), near i]
  have upperInt : |z i| < 2 := by exact_mod_cast upper
  rw [eq] at big
  have lowerInt : 1 < |z i| := by
    unfold realGain at big
    exact_mod_cast big
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Rounding a mixture of two arm lifts

The kernel equations hold throughout the segment. A strict error
smaller than one preserves every integral value and keeps every
integer rounding of a point in the unit interval binary.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {n h : ℕ} {T : Matrix (Fin h) (Fin n) ℤ} {F J : Finset (Fin n)}
  {u v w : Fin n → ℤ} {t : ℝ}

theorem armMix_kernel (hu : ArmLift T F J u) (hv : ArmLift T F J v) (t : ℝ) :
    realMatrix T *ᵥ armMix u v t = 0 := by
  rw [armMix, mulVec_add, mulVec_smul, mulVec_smul, real_image, real_image, hu.ker, hv.ker]
  ext
  simp [realGain]

theorem armMix_exact (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1)
    (i : Fin n) {z : ℤ} (eq : armMix u v t i = (z : ℝ)) : w i = z := by
  have hi := close i
  rw [eq, ← Int.cast_sub, ← Int.cast_abs] at hi
  have small : |z - w i| < 1 := by exact_mod_cast hi
  have := abs_lt.mp small
  omega

theorem ArmLift.of_round (hu : ArmLift T F J u) (hv : ArmLift T F J v)
    (lo : 0 ≤ t) (hi : t ≤ 1) (ker : T *ᵥ w = 0)
    (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1) : ArmLift T F J w := by
  refine ⟨ker, ?_, ?_⟩
  · intro i hF
    have box : 0 ≤ armMix u v t i ∧ armMix u v t i ≤ 1 := by
      rcases hu.bits i hF with a|a <;> rcases hv.bits i hF with b|b <;>
        simp only [armMix, realGain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b,
          Int.cast_zero, Int.cast_one] <;> constructor <;> linarith
    have near := abs_lt.mp (close i)
    have lb : -1 < w i := by exact_mod_cast (show -1 < (w i : ℝ) by linarith)
    have ub : w i < 2 := by exact_mod_cast (show (w i : ℝ) < 2 by linarith)
    omega
  intro i hJ
  apply armMix_exact close
  simp [armMix, realGain, hu.pins i hJ, hv.pins i hJ]

/-- Subtracting the rounding from the endpoint sum negates the error
relative to the complementary mixture. -/
theorem armMix_complement (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1) :
    ∀ i, |armMix v u t i - ((u + v - w) i : ℝ)| < 1 := by
  intro i
  have eq : armMix v u t i - ((u + v - w) i : ℝ) = (w i : ℝ) - armMix u v t i := by
    simp [armMix, realGain]
    ring
  rw [eq, abs_sub_comm]
  exact close i

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Paired arm rounding and equal midpoint readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

/-- Round once in the entire kernel and use the complement to preserve
the total exactly, including on unbounded auxiliary coordinates. -/
theorem armRounding :
    ∀ {n h : ℕ} {ι : Type} (T : Matrix (Fin h) (Fin n) ℤ) (F J : Finset (Fin n))
      (π : ι → Fin n), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      ∀ u v, ArmLift T F J u → ArmLift T F J v →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ q : ι → ℤ, (∀ i, armMix u v t (π i) = (q i : ℝ)) →
      ∃ w w', ArmLift T F J w ∧ ArmLift T F J w' ∧ w + w' = u + v ∧
        w ∘ π = q ∧ w' ∘ π = u ∘ π + v ∘ π - q ∧
        (∀ i, |armMix u v t i - (w i : ℝ)| < 1) ∧ ∀ i, |armMix v u t i - (w' i : ℝ)| < 1 := by
  intro n h ι T F J π tu full u v hu hv t lo hi q read
  obtain ⟨w, ker, close⟩ := round_kernel tu full _ (armMix_kernel hu hv t)
  have other : T *ᵥ (u + v - w) = 0 := by
    rw [mulVec_sub, mulVec_add, hu.ker, hv.ker, ker, add_zero, sub_zero]
  have rest := armMix_complement close
  have eq : w ∘ π = q := funext fun i ↦ armMix_exact close _ (read i)
  refine ⟨w, u + v - w, hu.of_round hv lo hi ker close, hv.of_round hu lo hi other rest,
    add_sub_cancel _ _, eq, ?_, close, rest⟩
  rw [← eq]
  rfl

/-- When the endpoint readings sum to twice q, a pair of lifts with
the same reading q preserves the sum and stays close to the midpoint. -/
theorem ArmRounding.midpoint (rounding : (
    ∀ {n h : ℕ} {ι : Type} (T : Matrix (Fin h) (Fin n) ℤ) (F J : Finset (Fin n))
      (π : ι → Fin n), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      ∀ u v, ArmLift T F J u → ArmLift T F J v →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ q : ι → ℤ, (∀ i, armMix u v t (π i) = (q i : ℝ)) →
      ∃ w w', ArmLift T F J w ∧ ArmLift T F J w' ∧ w + w' = u + v ∧
        w ∘ π = q ∧ w' ∘ π = u ∘ π + v ∘ π - q ∧
        (∀ i, |armMix u v t i - (w i : ℝ)| < 1) ∧ ∀ i, |armMix v u t i - (w' i : ℝ)| < 1)) {n h : ℕ} {ι : Type}
    {T : Matrix (Fin h) (Fin n) ℤ} {F J : Finset (Fin n)} (π : ι → Fin n)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {u v : Fin n → ℤ} (hu : ArmLift T F J u) (hv : ArmLift T F J v)
    {q : ι → ℤ} (read : u ∘ π + v ∘ π = (2 : ℤ) • q) :
    ∃ w w', ArmLift T F J w ∧ ArmLift T F J w' ∧ w + w' = u + v ∧
      w ∘ π = q ∧ w' ∘ π = q ∧
      (∀ i, |armMix u v (1 / 2) i - (w i : ℝ)| < 1) ∧
      ∀ i, |armMix u v (1 / 2) i - (w' i : ℝ)| < 1 := by
  have mid (i) : armMix u v (1 / 2) (π i) = (q i : ℝ) := by
    have int : u (π i) + v (π i) = 2 * q i := congrFun read i
    have real : (u (π i) : ℝ) + v (π i) = 2 * q i := by exact_mod_cast int
    simp [armMix, realGain]
    linarith
  obtain ⟨w, w', hw, hw', sum, eq, eq', close, rest⟩ :=
    rounding T F J π tu full u v hu hv (1 / 2) (by norm_num) (by norm_num) q mid
  rw [read, two_smul, add_sub_cancel_right] at eq'
  have symm : armMix v u (1 / 2) = armMix u v (1 / 2) := by
    unfold armMix
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]
  rw [symm] at rest
  exact ⟨w, w', hw, hw', sum, eq, eq', close, rest⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Testing a gain direction using two words

Perturb a point with interior margin δ by δ times an arbitrary signed
kernel vector in the unit box. TU optimization gives a word above
the perturbed price and a word below the original price.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem word_above (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (W : Matrix (Fin r) (Fin N) ℤ) (a : Fin r → ℝ) (x : Fin N → ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ u ∈ sites T W univ 1, a ⬝ᵥ (realMatrix W *ᵥ x) ≤ a ⬝ᵥ u := by
  obtain ⟨y,hy,yt,price,_⟩ := tu_word tu full x (a ᵥ* realMatrix W) box ht
  rw [← dotProduct_mulVec,← dotProduct_mulVec,real_image] at price
  refine ⟨_,⟨W *ᵥ y,⟨y,fun i hi ↦ False.elim (hi (mem_univ i)),hy,yt,by simp⟩,?_⟩,price⟩
  simp

theorem width_price (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {y : Fin N → ℝ} (hy : InFace T univ d y) (a : Fin r → ℤ)
    (x : Fin N → ℝ) (box : ∀ i, |x i| ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ u ∈ sites T W univ 1, ∃ v ∈ sites T W univ 1,
      (1 / (2 * (d.factorial : ℝ))) * (realGain (a ᵥ* W) ⬝ᵥ x) ≤ realGain a ⬝ᵥ (u - v) := by
  let δ := 1 / (2 * (d.factorial : ℝ))
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have pos : 0 < δ := by unfold δ; positivity
  have half : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have margin (i : Fin N) : δ ≤ y i ∧ y i ≤ 1/2 := hy.2.1 i (mem_univ i)
  have first (i) : 0 ≤ y i ∧ y i ≤ 1 :=
    ⟨pos.le.trans (margin i).1,(margin i).2.trans (by norm_num)⟩
  have second (i) : 0 ≤ (y + δ • x) i ∧ (y + δ • x) i ≤ 1 := by
    obtain ⟨lo,hi⟩ := margin i
    have b := mul_le_mul_of_nonneg_left (box i) pos.le
    rw [← abs_of_pos pos,← abs_mul,abs_le] at b
    rw [abs_of_pos pos] at b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith
  obtain ⟨v,hv,bot⟩ := word_above tu full W (-realGain a) y first hy.2.2
  obtain ⟨u,hu,top⟩ := word_above tu full W (realGain a) _ second
    (by rw [mulVec_add,mulVec_smul,hy.2.2,ht,smul_zero,add_zero])
  rw [neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at bot
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at top
  have cast : realGain (a ᵥ* W) = realGain a ᵥ* realMatrix W :=
    funext fun i ↦ (Int.castRingHom ℝ).map_vecMul W a i
  refine ⟨u,hu,v,hv,?_⟩
  rw [cast,← dotProduct_mulVec,dotProduct_sub]
  change δ * _ ≤ _
  linarith

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Integral coordinates of lifted positive circuits

Rounding a lift with integral projection preserves every projected entry.
Faithfulness then fixes the entire lift. The circuit bound leaves only
zero and signed units as possible coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n}

private theorem same_projection (c : Coupled T E π) {y z : Fin n → ℝ}
    (hy : realMatrix E *ᵥ y = 0) (hz : realMatrix E *ᵥ z = 0)
    (eq : y ∘ π = z ∘ π) : y = z := by
  apply sub_eq_zero.mp
  apply c.faithful
  · rw [mulVec_sub, hy, hz, sub_self]
  · change y ∘ π - z ∘ π = 0
    rw [eq, sub_self]

private theorem integral_lift (c : Coupled T E π) {x : Fin N → ℤ} {y : Fin n → ℝ}
    (hy : realMatrix E *ᵥ y = 0) (proj : y ∘ π = realGain x) :
    ∃ z : Fin n → ℤ, y = realGain z := by
  obtain ⟨z, hz, near⟩ := round_kernel c.tu c.full y hy
  refine ⟨z, same_projection c hy ?_ ?_⟩
  · rw [real_image, hz]
    ext
    simp [realGain]
  · rw [proj]
    funext i
    have hi : y (π i) = (x i : ℝ) := congrFun proj i
    have err := near (π i)
    rw [hi] at err
    have diff : |x i - z (π i)| < 1 := by exact_mod_cast err
    rw [abs_lt] at diff
    have eq : x i = z (π i) := by omega
    simp [realGain, eq]

/-- Every coordinate of the lift, including an auxiliary trace, is zero
or a signed unit. The allowed support of the original circuit is arbitrary. -/
theorem Coupled.unit_lift {F : Finset (Fin N)} (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T F x) {y : Fin n → ℝ} (hy : realMatrix E *ᵥ y = 0)
    (proj : y ∘ π = realGain x) : ∀ i, y i = 0 ∨ |y i| = 1 := by
  have full : PositiveCircuit T univ x := ⟨⟨fun _ hi ↦ by simp at hi, hx.1.2⟩, hx.2⟩
  obtain ⟨u, hu, pu, bound⟩ := c.circuit full
  have eq := same_projection c hu hy (pu.trans proj.symm)
  obtain ⟨z, rfl⟩ := integral_lift c hy proj
  intro i
  have hi := bound i
  rw [eq] at hi
  change |(z i : ℝ)| ≤ 1 at hi
  have small : |z i| ≤ 1 := by exact_mod_cast hi
  have cases : z i = 0 ∨ |z i| = 1 := by
    rw [← abs_eq_zero]
    have := abs_nonneg (z i)
    omega
  unfold realGain
  exact_mod_cast cases

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Expressing the original gains in an extended integral basis

An integral row in the joint space has integral coordinates in the
extended basis. The first block of coordinates vanishes when evaluated
on a solution of the equations, over both the integers and the reals.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.SharpCompression

open Matrix Module Cap Saturation

variable {N h r t s : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {U : Matrix (Fin t) (Fin N) ℤ} {V : Matrix (Fin s) (Fin N) ℤ}

theorem factor (B : Basis (Fin t ⊕ Fin s) ℤ (integralPoints (rowSpace T ⊔ rowSpace W)))
    (split : fromRows U V = Matrix.of fun i ↦ (B i).val) :
    ∃ (A : Matrix (Fin r) (Fin t) ℤ) (C : Matrix (Fin r) (Fin s) ℤ), W = A * U + C * V := by
  have mem (i) : W.row i ∈ integralPoints (rowSpace T ⊔ rowSpace W) :=
    show (overQ W).row i ∈ rowSpace T ⊔ rowSpace W from
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  let R := Matrix.of fun i j ↦ B.repr ⟨W.row i, mem i⟩ j
  have eq : W = R * fromRows U V := by
    rw [split]
    ext i j
    have he := congrArg (integralPoints (rowSpace T ⊔ rowSpace W)).subtype
      (B.sum_repr ⟨W.row i, mem i⟩)
    rw [map_sum] at he
    simpa [Matrix.mul_apply, R, Finset.sum_apply] using (congrFun he j).symm
  refine ⟨R.submatrix id Sum.inl, R.submatrix id Sum.inr, eq.trans ?_⟩
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem restrict (top : rowSpace U = rowSpace T)
    {A : Matrix (Fin r) (Fin t) ℤ} {C : Matrix (Fin r) (Fin s) ℤ} (eq : W = A * U + C * V) :
    (∀ x : Fin N → ℤ, T *ᵥ x = 0 → W *ᵥ x = C *ᵥ (V *ᵥ x)) ∧
    (∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = realMatrix C *ᵥ (realMatrix V *ᵥ x)) := by
  constructor
  · intro x hx
    have zero : U *ᵥ x = 0 := int_combined_kernel_mono (top.le.trans le_sup_left) hx hx
    rw [eq, add_mulVec, ← mulVec_mulVec, zero, mulVec_zero, zero_add, mulVec_mulVec]
  intro x hx
  have zero := real_kernel_mono top.le hx
  have cast : realMatrix W = realMatrix A * realMatrix U + realMatrix C * realMatrix V := by
    rw [eq, realMatrix, Matrix.map_add, Matrix.map_mul, Matrix.map_mul]
    · rfl
    exact map_add _
  rw [cast, add_mulVec, ← mulVec_mulVec, zero, mulVec_zero, zero_add, mulVec_mulVec]

end GroupOptimization.DeltaModularIP.Shared.Gain.SharpCompression

/-! # Compressing a pair of rational row spaces at their original caps

Extend a basis of the integral points of the equation space to a
basis of the integral points of the joint space. Taking the added
rows as gains gives a saturated presentation at both stages, so
neither bound on the maximal minors needs to increase.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Saturation Cap Intersection

private theorem basis_minors {N d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {X : Submodule ℚ (Fin N → ℚ)} (b : Basis J ℤ (integralPoints X)) (cap : rho X ≤ d) :
    MaxMinors (Matrix.of fun i ↦ (b i).val) d := by
  refine ⟨?_, fun I ↦ (maximal_bound b I).trans cap⟩
  obtain ⟨I, eq⟩ := attains b
  exact ⟨I, Int.natAbs_ne_zero.mp (eq.trans_ne (rho_pos X).ne')⟩

theorem integralCompression :
    ∀ {N h r d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      rho (rowSpace T) ≤ d → rho (rowSpace T ⊔ rowSpace W) ≤ d →
      ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ)
        (C : Matrix (Fin r) (Fin s) ℤ),
        s = finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ∧
        Frame U V d ∧ rowSpace U = rowSpace T ∧
        rowSpace U ⊔ rowSpace V = rowSpace T ⊔ rowSpace W ∧
        (∀ x : Fin N → ℤ, T *ᵥ x = 0 → W *ᵥ x = C *ᵥ (V *ᵥ x)) ∧
        (∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
          realMatrix W *ᵥ x = realMatrix C *ᵥ (realMatrix V *ᵥ x)) := by
  intro N h r d T W top joint
  let b := Module.finBasis ℤ (integralPoints (rowSpace T))
  obtain ⟨s, hs, B, first⟩ := Intersection.extend
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace W from le_sup_left) b
  let V : Matrix (Fin s) (Fin N) ℤ := Matrix.of fun i ↦ (B (.inr i)).val
  have split : fromRows (rows b) V = Matrix.of fun i ↦ (B i).val := by
    ext (i | i) j
    · exact congrFun (first i).symm j
    · rfl
  obtain ⟨A, C, eq⟩ := SharpCompression.factor B split
  have same := (presents_rows b).2
  refine ⟨_, s, rows b, V, C, ?_, ⟨basis_minors b top, ?_⟩, same, ?_,
    SharpCompression.restrict same eq⟩
  · rw [finrank_integralPoints] at hs
    omega
  · rw [split]
    exact basis_minors B joint
  rw [← Complement.stack_space, ← StackedBound.span_of_stack, split]
  exact display_span B

theorem sharpCompression :
    open Finset in
    ∀ {N h r a d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      Cap.rho (Cap.rowSpace T) ≤ d → Cap.rho (Cap.rowSpace T ⊔ Cap.rowSpace W) ≤ d →
      finrank ℚ ↥(Cap.rowSpace T ⊔ Cap.rowSpace W) - finrank ℚ ↥(Cap.rowSpace T) ≤ a →
      ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ),
        s ≤ a ∧ Frame U V d ∧ Cap.rowSpace U = Cap.rowSpace T ∧
          Cap.rowSpace U ⊔ Cap.rowSpace V = Cap.rowSpace T ⊔ Cap.rowSpace W := by
  intro N h r a d T W top joint bound
  obtain ⟨t, s, U, V, _, size, frame, same, both, _⟩ := integralCompression T W top joint
  exact ⟨t, s, U, V, size.trans_le bound, frame, same, both⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Transporting the solver through exact compression

A supported integral representative at scale one supplies integral
targets for the new gain rows. The class assumption is unchanged
because compression preserves the rational equation space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap Module

def ClassRounds (P : Family) (a d : ℕ) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → Frame T W d → Fits P T →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
      (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
      realMatrix W *ᵥ x = (L : ℝ) • realGain p →
      ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

private theorem int_mono {N h t : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {U : Matrix (Fin t) (Fin N) ℤ} {z : Fin N → ℤ}
    (sub : rowSpace U ≤ rowSpace T) (hz : T *ᵥ z = 0) : U *ᵥ z = 0 :=
  int_combined_kernel_mono (by simpa using sub) hz hz

theorem ClassRounds.transfer {P : Family} {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (solve : ClassRounds P a d ε L)
    (cap : rho (rowSpace T) ≤ d) (joint : rho (rowSpace T ⊔ rowSpace W) ≤ d)
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ a)
    (fits : Fits P T) (x : Fin N → ℝ) (z : Fin N → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε)
    (ht : realMatrix T *ᵥ x = 0) (hz : T *ᵥ z = 0)
    (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z)) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = (L : ℤ) • (W *ᵥ z) := by
  obtain ⟨t, s, U, V, hs, frame, top, both⟩ := sharpCompression T W cap joint rank
  have fitsU : Fits P U := by rwa [Fits, top]
  let v := x - (L : ℝ) • realGain z
  have te : realMatrix T *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_smul, real_image, hz, ht]
    ext
    simp [realGain]
  have we : realMatrix W *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_smul, real_image, hw, sub_self]
  have ve := combined_kernel_mono (le_sup_right.trans both.le) te we
  unfold v at ve
  rw [mulVec_sub, mulVec_smul, real_image, sub_eq_zero] at ve
  obtain ⟨y, hy, hu, hv⟩ := solve U V hs frame fitsU x (V *ᵥ z) box (real_kernel_mono top.le ht) ve
  have du : U *ᵥ (y - (L : ℤ) • z) = 0 := by
    rw [mulVec_sub, mulVec_smul, hu, int_mono top.le hz, smul_zero, sub_zero]
  have dv : V *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub, mulVec_smul, hv, sub_self]
  have wy := int_combined_kernel_mono (le_sup_right.trans both.ge) du dv
  rw [mulVec_sub, mulVec_smul, sub_eq_zero] at wy
  exact ⟨y, hy, int_mono top.ge hu, wy⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The potential description depends only on the equation space -/


/-! # Changing the equation basis in a pricing panel

A saturated basis need only exist in the proof of the minor bounds.
The chosen gain rows remain complementary, and both gain hypotheses
descend to the original equations because their integer kernels agree.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap Saturation Intersection

theorem replaceTop {N h q r D : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (full : LinearIndependent ℚ (overQ T).row) (cap : rho (rowSpace T) ≤ D)
    (hw : Additional T K W) :
    ∃ U : Matrix (Fin h) (Fin N) ℤ, MaxMinors U D ∧ rowSpace U = rowSpace T ∧
      Additional U K W := by
  have dim : finrank ℤ (integralPoints (rowSpace T)) = h := by
    rw [finrank_integralPoints]
    exact (show Presents T (rowSpace T) from ⟨full, rfl⟩).dim
  let b := (Module.finBasis ℤ (integralPoints (rowSpace T))).reindex (finCongr dim)
  have same := (presents_rows b).2
  have joint : rowSpace (stack (rows b) W) = rowSpace (stack T W) := by
    rw [Complement.stack_space, Complement.stack_space, same]
  refine ⟨rows b, ⟨?_, fun I ↦ (maximal_bound b I).trans cap⟩, same,
    hw.selected, ?_, ?_⟩
  · obtain ⟨I, eq⟩ := attains b
    exact ⟨I, Int.natAbs_ne_zero.mp (eq.trans_ne (rho_pos _).ne')⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change h + r = finrank ℚ (rowSpace (stack (rows b) W))
    rw [joint]
    exact (show Presents (stack T W) _ from ⟨hw.full, rfl⟩).dim.symm
  · rw [joint, same, hw.span]

theorem topEffects {N h r B d : ℕ} {U T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (eq : rowSpace U = rowSpace T)
    (hs : Splits U W B) (hg : FullGains U W d) : Splits T W B ∧ FullGains T W d := by
  have ker (x : Fin N → ℤ) : U *ᵥ x = 0 ↔ T *ᵥ x = 0 :=
    ⟨fun hx ↦ int_combined_kernel_mono (eq.ge.trans le_sup_left) hx hx,
     fun hx ↦ int_combined_kernel_mono (eq.le.trans le_sup_left) hx hx⟩
  simpa only [Splits, FullGains, ker] using And.intro hs hg

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Recovering bounded coordinates of an integral reading -/


/-! # Decoding the maximizer and justifying rejection of infeasible readings -/


/-! # A positive conformal step for a single gain

A positive linear functional on an integral kernel vector is positive on
at least one direction of its conformal decomposition. In a TU kernel
that entire circuit fits in the signed box of the original vector.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff sign_agrees)

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {u w q : Fin N → ℤ}

private theorem positive_term (l : List (Term (Fin N)))
    (hw : ∀ t ∈ l, 0 < t.weight) (hp : 0 < realVec w ⬝ᵥ total l) :
    ∃ t ∈ l, 0 < w ⬝ᵥ t.dir := by
  induction l with
  | nil => simp at hp
  | cons t l ih =>
    rw [total_cons, dotProduct_add, Term.value, dotProduct_smul, smul_eq_mul, realVec_dot] at hp
    rcases lt_or_ge 0 (w ⬝ᵥ t.dir) with ht | ht
    · exact ⟨t,List.mem_cons_self,ht⟩
    have hn := mul_nonpos_of_nonneg_of_nonpos (hw t List.mem_cons_self).le
      (show ((w ⬝ᵥ t.dir : ℤ) : ℝ) ≤ 0 by exact_mod_cast ht)
    obtain ⟨s,hs,he⟩ := ih (fun s hs ↦ hw s (List.mem_cons_of_mem _ hs))
      (hp.trans_le (add_le_of_nonpos_left hn))
    exact ⟨s,List.mem_cons_of_mem _ hs,he⟩

/-- Extract a positive conformal circuit without any bound on its gain. -/
theorem positive_conformal_circuit (ht : T.IsTotallyUnimodular)
    (hu : T *ᵥ u = 0) (hp : 0 < w ⬝ᵥ u) :
    ∃ q, Circuit (null T) q ∧ Conforms (realVec q) (realVec u) ∧ 0 < w ⬝ᵥ q := by
  obtain ⟨l,hl,_⟩ := integralDecomposition (UnitSpace.of_null ht) (null_iff.mpr hu)
  have pos : 0 < realVec w ⬝ᵥ total l := by
    rw [hl.sum, realVec_dot]
    exact_mod_cast hp
  obtain ⟨t,ht,hg⟩ := positive_term l (fun t h ↦ (hl.terms t h).1) pos
  obtain ⟨_,hq,hc⟩ := hl.terms t ht
  exact ⟨t.dir,hq,hc,hg⟩

theorem conformal_circuit_bounds (ht : T.IsTotallyUnimodular)
    (hq : Circuit (null T) q) (hc : Conforms (realVec q) (realVec u)) (j : Fin N) :
    min 0 (u j) ≤ q j ∧ q j ≤ max 0 (u j) := by
  have hb := abs_le.mp ((UnitSpace.of_null ht).unit _ hq j)
  have hs := sign_agrees hc j
  omega

theorem circuitStep :
    ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (w : Fin N → ℤ),
      T.IsTotallyUnimodular →
      (∀ q, Circuit (null T) q → |w ⬝ᵥ q| ≤ (d : ℤ)) → SmallStep T w d := by
  intro N h d T w ht bound u hu hp
  obtain ⟨q,hq,hc,hg⟩ := positive_conformal_circuit ht hu hp
  exact ⟨q,null_iff.mp hq.elementary.mem,hg,(le_abs_self _).trans (bound q hq),
    conformal_circuit_bounds ht hq hc⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A direct proof of conformal splitting for one gain row over TU equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem singleGain :
    open Matrix Circuits in
    ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
      T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d) → Splits T W d := by
  intro N h d T W tu full bound
  exact scalarSplitting T W (circuitStep T _ tu (circuitGainBound T W full bound))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Peeling conformal atoms from an integral kernel vector

A conformal circuit through any nonzero coordinate fits in the signed
box by total unimodularity. Every removal strictly decreases the sum
of the absolute coordinates and gives exact additivity coordinatewise.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff)

variable {n e : ℕ} {E : Matrix (Fin e) (Fin n) ℤ} {u q : Fin n → ℤ}

/-- Minimal support rules out any proper nonzero coordinate restriction. -/
theorem atom_of_circuit (tu : E.IsTotallyUnimodular) (hq : Circuit (null E) q) :
    Atom E q := by
  refine ⟨null_iff.mp hq.elementary.mem, fun he ↦ hq.elementary.ne (by simp [he]),
    (UnitSpace.of_null tu).unit _ hq, ?_⟩
  intro v ker keep
  by_cases nz : v = 0
  · exact Or.inl nz
  have sub : Function.support (realVec v) ⊆ Function.support (realVec q) := by
    simp only [support_realVec]
    intro i hi
    exact fun h ↦ hi (((keep i).resolve_left hi).trans h)
  have eq := hq.elementary.minimal _ (null_iff.mpr ker) (by simpa using nz) sub
  simp only [support_realVec] at eq
  right
  funext i
  rcases keep i with h | h
  · by_contra ne
    have hi : i ∈ Function.support q := fun hx ↦ ne (h.trans hx.symm)
    exact (show i ∈ Function.support v by rwa [eq]) h
  exact h

private theorem peel (tu : E.IsTotallyUnimodular) (ker : E *ᵥ u = 0) (nz : u ≠ 0) :
    ∃ q, Atom E q ∧ ∀ a, min 0 (u a) ≤ q a ∧ q a ≤ max 0 (u a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  obtain ⟨q, hq, hc, _⟩ := conformalAt (UnitSpace.of_null tu).stable
    (null_iff.mpr ker) (i := i) (by simpa using hi)
  exact ⟨q, atom_of_circuit tu hq, conformal_circuit_bounds tu hq hc⟩

theorem atomization :
    ∀ {n e : ℕ} (E : Matrix (Fin e) (Fin n) ℤ), E.IsTotallyUnimodular →
      ∀ u : Fin n → ℤ, E *ᵥ u = 0 →
        ∃ (m : ℕ) (f : Fin m → Fin n → ℤ), (∀ i, Atom E (f i)) ∧
          (∀ a, ∑ i, f i a = u a) ∧ (∀ a, ∑ i, |f i a| = |u a|) ∧
          (∀ i a, min 0 (u a) ≤ f i a ∧ f i a ≤ max 0 (u a)) := by
  intro n e E tu u ker
  induction hn : (∑ a, (u a).natAbs) using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases nz : u = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [nz], by simp [nz], fun i ↦ i.elim0⟩
    obtain ⟨q, atom, fit⟩ := peel tu ker nz
    have abs_sum (a) : |q a| + |(u - q) a| = |u a| := by
      have := fit a
      simp only [Pi.sub_apply, abs_eq_max_neg]
      omega
    have smaller : (∑ a, ((u - q) a).natAbs) < d := by
      rw [← hn]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp atom.nz
      refine sum_lt_sum (fun a _ ↦ ?_) ⟨i, mem_univ _, ?_⟩
      · have h := abs_sum a
        simp only [← Int.natCast_natAbs] at h
        omega
      · have h := abs_sum i
        simp only [← Int.natCast_natAbs] at h
        have := Int.natAbs_pos.mpr hi
        omega
    have rem : E *ᵥ (u - q) = 0 := by rw [mulVec_sub, ker, atom.ker, sub_zero]
    obtain ⟨m, f, atoms, total, mass, box⟩ := ih _ smaller (u - q) rem rfl
    refine ⟨m + 1, Fin.cons q f, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using atom
      | succ i => simpa using atoms i
    · intro a
      simp [Fin.sum_univ_succ, total]
    · intro a
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mass] using abs_sum a
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using fit a
      | succ i =>
        have hb := box i a
        have := fit a
        rw [Pi.sub_apply] at hb
        simp only [Fin.cons_succ]
        omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Content and primitive direction of an integral gain

Choose the least positive integral linear combination of the entries.
A nonzero remainder on division by this number would itself be a
smaller positive combination. The coefficients therefore give a
Bézout witness after dividing out the content.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {r : ℕ}

theorem primitive_gain (x : Fin r → ℤ) (hx : x ≠ 0) :
    ∃ (p q : Fin r → ℤ) (n : ℕ), 0 < n ∧ q ⬝ᵥ p = 1 ∧ x = (n : ℤ) • p := by
  classical
  have pos : ∃ n : ℕ, 0 < n ∧ ∃ q : Fin r → ℤ, q ⬝ᵥ x = (n : ℤ) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    rcases lt_or_gt_of_ne hi with h|h
    · refine ⟨(-x i).toNat,by omega,-Pi.single i 1,?_⟩
      rw [neg_dotProduct,single_dotProduct,one_mul,Int.toNat_of_nonneg (by omega)]
    · refine ⟨(x i).toNat,by omega,Pi.single i 1,?_⟩
      rw [single_dotProduct,one_mul,Int.toNat_of_nonneg h.le]
  let n := Nat.find pos
  obtain ⟨hn,q,hq⟩ := Nat.find_spec pos
  change q ⬝ᵥ x = (n : ℤ) at hq
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  have divides (i) : (n : ℤ) ∣ x i := by
    apply Int.dvd_of_emod_eq_zero
    have hlo := Int.emod_nonneg (x i) hp.ne'
    have hhi := Int.emod_lt_of_pos (x i) hp
    by_contra h
    apply Nat.find_min pos (m := (x i % (n : ℤ)).toNat) (show _ < n by omega)
    refine ⟨by omega,Pi.single i 1 - (x i / (n : ℤ)) • q,?_⟩
    rw [sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,hq,smul_eq_mul,
      Int.toNat_of_nonneg hlo,Int.emod_def,mul_comm]
  choose p he using divides
  have e : x = (n : ℤ) • p := funext he
  refine ⟨p,q,n,hn,?_,e⟩
  rw [e,dotProduct_smul,smul_eq_mul] at hq
  exact mul_left_cancel₀ hp.ne' (hq.trans (mul_one _).symm)

private theorem content_dvd {p q v : Fin r → ℤ} {m n : ℕ}
    (h : q ⬝ᵥ p = 1) (e : (n : ℤ) • p = (m : ℤ) • v) : m ∣ n := by
  have d := congrArg (fun y ↦ q ⬝ᵥ y) e
  simp only [dotProduct_smul,smul_eq_mul,h,mul_one] at d
  exact Int.natCast_dvd_natCast.mp ⟨_,d⟩

/-- A nonzero gain has a unique positive multiple and primitive direction. -/
theorem primitive_gain_unique {p q v w : Fin r → ℤ} {m n : ℕ}
    (hn : 0 < n) (hp : q ⬝ᵥ p = 1) (hv : w ⬝ᵥ v = 1)
    (e : (n : ℤ) • p = (m : ℤ) • v) : n = m ∧ p = v := by
  have he := Nat.dvd_antisymm (content_dvd hv e.symm) (content_dvd hp e)
  subst m
  exact ⟨rfl,smul_right_injective _ (show (n : ℤ) ≠ 0 by omega) e⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Recursing on the positive gain multiplier

The two parts after a proper cut have strictly smaller positive
multipliers. Both lie in the signed box of the parent word, so the
coordinate sign conditions survive concatenation of the two lists.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

namespace CutEquivalence

private theorem inherit_sign {u a b : ℤ} (box : min 0 u ≤ a ∧ a ≤ max 0 u)
    (hs : (0 ≤ a → 0 ≤ b) ∧ (a ≤ 0 → b ≤ 0)) :
    (0 ≤ u → 0 ≤ b) ∧ (u ≤ 0 → b ≤ 0) :=
  ⟨fun _ ↦ hs.1 (by omega),fun _ ↦ hs.2 (by omega)⟩

theorem decompose (cut : ProperCuts T W B) {p q : Fin r → ℤ} (primitive : q ⬝ᵥ p = 1)
    (n : ℕ) (u : Fin N → ℤ) (hn : 0 < n) (hu : T *ᵥ u = 0)
    (gain : W *ᵥ u = (n : ℤ) • p) :
    ∃ (k : ℕ) (v : Fin k → Fin N → ℤ) (w : Fin k → ℕ), ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ W *ᵥ v i = (w i : ℤ) • p ∧
        (1 ≤ w i ∧ w i ≤ B) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0) := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rcases le_or_gt n B with small|large
    · exact ⟨1,fun _ ↦ u,fun _ ↦ n,by simp,fun _ ↦ ⟨hu,gain,⟨hn,small⟩,fun _ ↦ ⟨id,id⟩⟩⟩
    obtain ⟨a,j,hj,hjn,ha,ga,box⟩ := cut u p q n hu primitive gain large
    have ht : T *ᵥ (u-a) = 0 := by rw [mulVec_sub,hu,ha,sub_zero]
    have hg : W *ᵥ (u-a) = ((n-j : ℕ) : ℤ) • p := by
      rw [mulVec_sub,gain,ga,Nat.cast_sub hjn.le,sub_smul]
    obtain ⟨k,v,w,hv,vok⟩ := ih j hjn a hj ha ga
    obtain ⟨l,y,z,hy,yok⟩ := ih (n-j) (by omega) (u-a) (by omega) ht hg
    refine ⟨k+l,Fin.append v y,Fin.append w z,?_,?_⟩
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hv,hy,add_sub_cancel]
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      obtain ⟨ht',hg',hb,hs⟩ := vok i
      exact ⟨ht',hg',hb,fun t ↦ inherit_sign (box t) (hs t)⟩
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨ht',hg',hb,hs⟩ := yok i
      refine ⟨ht',hg',hb,fun t ↦ inherit_sign ?_ (hs t)⟩
      have := box t
      rw [Pi.sub_apply]
      omega

end CutEquivalence

theorem ProperCuts.splits (cut : ProperCuts T W B) : Splits T W B := by
  intro u hu hne
  obtain ⟨p,q,n,hn,hq,hg⟩ := primitive_gain (W *ᵥ u) hne
  obtain ⟨k,v,w,hs,hv⟩ := CutEquivalence.decompose cut hq n u hn hu hg
  exact ⟨p,q,k,v,w,hq,hs,hv⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A bounded splitting yields a proper cut

Compare the sum of the gain multipliers with the prescribed content.
Uniqueness of the primitive direction puts every piece on the desired
ray. Any one piece then works, since its weight is below the content.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- The sign constraints on all summands bound each one in the signed box. -/
theorem CutEquivalence.piece_bounds {k : ℕ} {u : Fin N → ℤ} {v : Fin k → Fin N → ℤ}
    (hs : ∑ i, v i = u)
    (sign : ∀ i j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0)) (i : Fin k) (j : Fin N) :
    min 0 (u j) ≤ v i j ∧ v i j ≤ max 0 (u j) := by
  have total : ∑ t, v t j = u j := by
    simpa only [Finset.sum_apply] using congrFun hs j
  rcases le_total 0 (u j) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨(sign i j).1 h,(single_le_sum (fun t _ ↦ (sign t j).1 h) (mem_univ i)).trans_eq total⟩
  · rw [min_eq_right h,max_eq_left h]
    have hneg : -(v i j) ≤ ∑ t, -(v t j) :=
      single_le_sum (fun t _ ↦ neg_nonneg.mpr ((sign t j).2 h)) (mem_univ i)
    rw [sum_neg_distrib,total,neg_le_neg_iff] at hneg
    exact ⟨hneg,(sign i j).2 h⟩

theorem Splits.properCuts (split : Splits T W B) : ProperCuts T W B := by
  intro u p q n hu hp hg large
  have hn : 0 < n := by omega
  have ne : W *ᵥ u ≠ 0 := by
    intro he
    have e := congrArg (fun y ↦ q ⬝ᵥ y) (hg.symm.trans he)
    simp only [dotProduct_smul,hp,smul_eq_mul,mul_one,dotProduct_zero] at e
    omega
  obtain ⟨a,b,k,v,w,ha,hs,ok⟩ := split u hu ne
  have total : (n : ℤ) • p = ((∑ i, w i : ℕ) : ℤ) • a := by
    rw [← hg,← hs,mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ ↦ (ok i).2.1
  obtain ⟨hw,rfl⟩ := primitive_gain_unique hn hp ha total
  have hk : 0 < k := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hw
    omega
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨ht,he,⟨hl,hr⟩,_⟩ := ok i
  exact ⟨v i,w i,hl,hr.trans_lt large,ht,he,
    CutEquivalence.piece_bounds hs (fun t ↦ (ok t).2.2.2) i⟩

theorem cutEquivalence :
    ∀ {N h r B : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < B → (ProperCuts T W B ↔ Splits T W B) := by
  intro N h r B T W _
  exact ⟨ProperCuts.splits,Splits.properCuts⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Conformal steps of prescribed weight

Select lots of weight B! among the pieces of a conformal splitting.
The selected pieces and the leftover pieces both respect the original
signs, so the prescribed step stays in the coordinate box.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- Select a prescribed multiple of the primitive gain, leaving room for batching. -/
theorem Splits.advance (split : Splits T W B) (hB : 0 < B)
    (u : Fin N → ℤ) (p q : Fin r → ℤ) (n j : ℕ)
    (ht : T *ᵥ u = 0) (hp : q ⬝ᵥ p = 1) (hw : W *ᵥ u = (n : ℤ) • p)
    (div : B.factorial ∣ j) (large : B * B.factorial + j ≤ n) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  have hn : 0 < n := (Nat.mul_pos hB (Nat.factorial_pos B)).trans_le
    ((Nat.le_add_right _ _).trans large)
  have ne : W *ᵥ u ≠ 0 := by
    intro e
    have eq := congrArg (fun y ↦ q ⬝ᵥ y) (hw.symm.trans e)
    simp only [dotProduct_smul, hp, smul_eq_mul, mul_one, dotProduct_zero] at eq
    omega
  obtain ⟨a, b, k, v, w, ha, hs, ok⟩ := split u ht ne
  have gain (s : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ s, v i) = ((∑ i ∈ s, w i : ℕ) : ℤ) • a := by
    rw [mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ ↦ (ok i).2.1
  have total := gain univ
  rw [hs, hw] at total
  obtain ⟨weight, rfl⟩ := primitive_gain_unique hn hp ha total
  obtain ⟨m, hm⟩ := div
  rw [Nat.mul_comm] at hm
  obtain ⟨s, sub, size⟩ := lots univ w hB (fun i _ ↦ (ok i).2.2.1) m
    (by rw [← weight, ← hm]; exact large)
  refine ⟨∑ i ∈ s, v i, ?_, by rw [gain, size, ← hm], ?_⟩
  · rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ (ok i).1
  intro i
  have sum := congrFun ((sum_sdiff (f := v) sub).trans hs) i
  rw [Pi.add_apply] at sum
  rcases le_total 0 (u i) with hi | hi
  · have pos (t : Finset (Fin k)) : 0 ≤ (∑ j ∈ t, v j) i := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ ((ok j).2.2.2 i).1 hi
    exact ⟨(min_le_left _ _).trans (pos s),
      (le_add_of_nonneg_left (pos _)).trans (sum.le.trans (le_max_right _ _))⟩
  · have neg (t : Finset (Fin k)) : (∑ j ∈ t, v j) i ≤ 0 := by
      rw [Finset.sum_apply]
      exact sum_nonpos fun j _ ↦ ((ok j).2.2.2 i).2 hi
    exact ⟨(min_le_right _ _).trans (sum.ge.trans (add_le_of_nonpos_left (neg _))),
      (neg s).trans (le_max_left _ _)⟩

/-- Absorb the content of a nonprimitive direction into both weights.
The zero direction admits the zero step. -/
theorem Splits.advance_multiple (split : Splits T W B) (hB : 0 < B)
    (u : Fin N → ℤ) (p : Fin r → ℤ) (n j : ℕ)
    (ht : T *ᵥ u = 0) (hw : W *ᵥ u = (n : ℤ) • p)
    (div : B.factorial ∣ j) (large : B * B.factorial + j ≤ n) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  by_cases hz : p = 0
  · exact ⟨0, mulVec_zero _, by simp [hz], fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
  obtain ⟨a, q, m, hm, ha, rfl⟩ := primitive_gain p hz
  rw [← mul_smul, ← Nat.cast_mul] at hw ⊢
  apply split.advance hB u a q (n * m) (j * m) ht ha hw (dvd_mul_of_dvd_left div m)
  have bound := Nat.mul_le_mul_right m large
  rw [Nat.add_mul] at bound
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hm) _).trans bound

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A primitive integral row of nearly minimal width

Each integral row attains its width on a pair of points of the finite
set. Consequently the supremum of all common lower bounds is again a
common lower bound. Increasing it by half exposes a short row.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {K : ℝ}

private theorem width_threshold (fin : S.Finite) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ¬ Wide S ((3/2 : ℝ) * D) := by
  classical
  let bounds := {d : ℝ | Wide S d}
  have ne : bounds.Nonempty := ⟨K,wide⟩
  have max_pair (a : Fin (n+1) → ℤ) (ha : a ≠ 0) :
      ∃ x ∈ S, ∃ y ∈ S, ∀ d ∈ bounds, d ≤ realGain a ⬝ᵥ (x - y) := by
    obtain ⟨x,hx,y,hy,_⟩ := wide a ha
    have pairs := fin.prod fin
    have somePair : pairs.toFinset.Nonempty :=
      ⟨(x,y),pairs.mem_toFinset.mpr ⟨hx,hy⟩⟩
    obtain ⟨p,hp,best⟩ := pairs.toFinset.exists_max_image
      (fun p ↦ realGain a ⬝ᵥ (p.1 - p.2)) somePair
    obtain ⟨h₁,h₂⟩ := pairs.mem_toFinset.mp hp
    refine ⟨p.1,h₁,p.2,h₂,fun d hd ↦ ?_⟩
    obtain ⟨v,hv,w,hw,le⟩ := (show Wide S d from hd) a ha
    exact le.trans (best (v,w) (pairs.mem_toFinset.mpr ⟨hv,hw⟩))
  obtain ⟨x,_,y,_,bound⟩ := max_pair (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
  have bounded : BddAbove bounds := ⟨_,fun _ h ↦ bound _ h⟩
  have le : K ≤ sSup bounds := le_csSup bounded wide
  refine ⟨sSup bounds,le,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,w,hw,m⟩ := max_pair a ha
    exact ⟨u,hu,w,hw,csSup_le ne m⟩
  intro bigger
  have : (3/2 : ℝ) * sSup bounds ≤ sSup bounds := le_csSup bounded bigger
  linarith

theorem short_row (fin : S.Finite) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ∃ a b : Fin (n+1) → ℤ, b ⬝ᵥ a = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ (3/2 : ℝ) * D := by
  obtain ⟨D,le,hd,fail⟩ := width_threshold fin hK wide
  unfold Wide at fail
  push Not at fail
  obtain ⟨v,hv,small⟩ := fail
  obtain ⟨a,b,m,hm,hab,rfl⟩ := primitive_gain v hv
  refine ⟨D,le,hd,a,b,hab,fun x hx y hy ↦ ?_⟩
  have bound := small x hx y hy
  have cast : realGain ((m : ℤ) • a) = (m : ℝ) • realGain a := by
    ext
    simp [realGain]
  rw [cast,smul_dotProduct,smul_eq_mul] at bound
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra! gt
  exact bound.not_ge (gt.le.trans (le_mul_of_one_le_left (by linarith) one))

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-!
# An arithmetic progression between a residue word and a word

If the difference is divisible by 2Q+1, move Q steps towards the
second word. The new word remains in the prescribed residue.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {p z v : Fin r → ℤ}

theorem WordGain.move (hp : WordGain T W F ((Q : ℤ) • p)) (hv : WordGain T W F v)
    (eq : (Q : ℤ) • p + ((2 * Q + 1 : ℕ) : ℤ) • z = v)
    (split : Splits T W B) (hB : 0 < B) (hq : B * B.factorial ∣ Q) (pos : 0 < Q) :
    realGain ((Q : ℤ) • p) + (Q : ℝ) • realGain z ∈ sites T W F Q := by
  obtain ⟨x,hx,bx,tx,wx⟩ := hp
  obtain ⟨y,hy,by',ty,wy⟩ := hv
  have diff : W *ᵥ (y - x) = ((2 * Q + 1 : ℕ) : ℤ) • z := by
    rw [mulVec_sub,wy,wx,← eq,add_sub_cancel_left]
  have le := Nat.le_of_dvd pos hq
  obtain ⟨u,tu,wu,sub⟩ := split.advance_multiple hB (y - x) z (2*Q+1) Q
    (by rw [mulVec_sub,tx,ty,sub_self]) diff ((dvd_mul_left ..).trans hq) (by omega)
  refine ⟨p+z,⟨x+u,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    have b := sub i
    simp only [Pi.sub_apply,hx i hi,hy i hi] at b
    rw [Pi.add_apply,hx i hi]
    omega
  · intro i
    have b := sub i
    rw [Pi.sub_apply] at b
    have := bx i
    have := by' i
    rw [Pi.add_apply]
    omega
  · rw [mulVec_add,tx,tu,add_zero]
  · rw [mulVec_add,wx,wu,smul_add]
  ext
  simp [realGain,mul_add]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Support tests for a finite convex hull -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Hull

variable {r : ℕ} {S : Set (Fin r → ℝ)}

theorem support (fin : S.Finite) (x : Fin r → ℝ)
    (best : ∀ c : Fin r → ℝ, ∃ u ∈ S, c ⬝ᵥ x ≤ c ⬝ᵥ u) :
    x ∈ convexHull ℝ S := by
  by_contra bad
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (fin.isClosed_convexHull ℝ) bad
  let b := Pi.basisFun ℝ (Fin r)
  let c := fun i ↦ f (b i)
  have lin (v : Fin r → ℝ) : c ⬝ᵥ v = f v := by
    have he := congrArg f (b.sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    rw [← he,dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show (b.repr v) i = v i from rfl,mul_comm]
  obtain ⟨u,hu,ok⟩ := best c
  rw [lin,lin] at ok
  exact ((below u (subset_convexHull ℝ S hu)).trans above).not_ge ok

theorem extrema (fin : S.Finite) (ne : S.Nonempty) (c : Fin r → ℝ) :
    ∃ u ∈ S, ∃ w ∈ S, c ⬝ᵥ w ≤ c ⬝ᵥ u ∧ (∀ z ∈ S, c ⬝ᵥ z ≤ c ⬝ᵥ u) ∧
      ∀ y ∈ convexHull ℝ S, c ⬝ᵥ w ≤ c ⬝ᵥ y := by
  classical
  have pos : fin.toFinset.Nonempty := by simpa
  obtain ⟨u,hu,top⟩ := fin.toFinset.exists_max_image (fun z ↦ c ⬝ᵥ z) pos
  obtain ⟨w,hw,low⟩ := fin.toFinset.exists_min_image (fun z ↦ c ⬝ᵥ z) pos
  refine ⟨u,fin.mem_toFinset.mp hu,w,fin.mem_toFinset.mp hw,top w hw,
    fun z hz ↦ top z (fin.mem_toFinset.mpr hz),?_⟩
  have lin : IsLinearMap ℝ (fun z ↦ c ⬝ᵥ z) :=
    ⟨dotProduct_add c,fun t z ↦ dotProduct_smul t c z⟩
  exact fun y hy ↦ convexHull_min (fun z hz ↦ low z (fin.mem_toFinset.mpr hz))
    (convex_halfSpace_ge lin (c ⬝ᵥ w)) hy

end GroupOptimization.DeltaModularIP.Shared.Gain.Hull

/-!
# Small lifts with one gain row

Double the fractional point and round it to a binary kernel word without
decreasing its signed gain. The doubled target leaves room to extract
the exact original weight in lots of size d!.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin 1) (Fin N) ℤ}

/-- The Bézout coefficient gives the sign of the objective. In one dimension
it also recovers the entire gain from the objective value. -/
private theorem double_word (s : BoundedStack T W d) (x : Fin N → ℝ)
    (a q : Fin 1 → ℤ) (j : ℕ) (ha : q ⬝ᵥ a = 1)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = (j : ℝ) • realGain a) :
    ∃ (z : Fin N → ℤ) (n : ℕ), (∀ i, z i = 0 ∨ z i = 1) ∧
      T *ᵥ z = 0 ∧ W *ᵥ z = (n : ℤ) • a ∧ 2 * j ≤ n := by
  have bin (i) : 0 ≤ ((2 : ℝ) • x) i ∧ ((2 : ℝ) • x) i ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [(box i).1, (box i).2]
  obtain ⟨z, hz, htz, obj, _⟩ := tu_word s.tu s.full ((2 : ℝ) • x)
    ((q 0 : ℝ) • realMatrix W 0) bin (by rw [mulVec_smul, ht, smul_zero])
  have qa : q 0 * a 0 = 1 := by simpa [dotProduct] using ha
  have qa' : (q 0 : ℝ) * (a 0 : ℝ) = 1 := by exact_mod_cast qa
  have val : (realMatrix W 0) ⬝ᵥ x = (j : ℝ) * (a 0 : ℝ) := congrFun hw 0
  have cast : (realMatrix W 0) ⬝ᵥ realGain z = ((W *ᵥ z) 0 : ℝ) :=
    ((Int.castRingHom ℝ).map_mulVec W z 0).symm
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, val, cast] at obj
  have ge : (2 : ℤ) * j ≤ q 0 * (W *ᵥ z) 0 := by
    rw [mul_left_comm (q 0 : ℝ) (j : ℝ), qa', mul_one] at obj
    exact_mod_cast obj
  refine ⟨z, (q 0 * (W *ᵥ z) 0).toNat, hz, htz, ?_, by omega⟩
  funext i
  rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (by omega),
    mul_comm (q 0), mul_assoc, qa, mul_one]

theorem firstLift :
    open Finset in
    ∀ d, 0 < d → SmallLift 1 d := by
  intro d hd
  let L := d * d.factorial
  refine ⟨1 / 2, L, by norm_num, Nat.mul_pos hd (Nat.factorial_pos _), ?_⟩
  intro N h r T W hr s x p box ht hw
  by_cases hp : p = 0
  · exact ⟨0, fun _ ↦ Or.inl rfl, mulVec_zero _, by simp [hp]⟩
  have one : r = 1 := by
    by_contra ne
    obtain rfl : r = 0 := by omega
    exact hp (Subsingleton.elim _ _)
  subst r
  obtain ⟨a, q, m, hm, ha, rfl⟩ := primitive_gain p hp
  have gain : realMatrix W *ᵥ x = ((L * m : ℕ) : ℝ) • realGain a := by
    rw [hw]
    ext i
    simp [realGain, mul_assoc]
  obtain ⟨z, n, hz, htz, hwz, ge⟩ := double_word s x a q _ ha box ht gain
  have split := singleGain T W s.tu s.full s.bound
  have div : d.factorial ∣ L * m := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ d) m
  have large : d * d.factorial + L * m ≤ n := by
    have := Nat.le_mul_of_pos_right L hm
    change L + L * m ≤ n
    omega
  obtain ⟨y, hty, hwy, hbox⟩ := split.advance hd z a q n (L * m) htz ha hwz div large
  refine ⟨y, fun i ↦ ?_, hty, by rw [hwy, Nat.cast_mul, mul_smul]⟩
  have := hbox i
  have := hz i
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Solving the gain equation on the selected columns

Use the signed determinant as a divisor of the factorial. The adjugate
then gives an integral solution on the pivot columns. Summing single
coordinates returns it to the original index set.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

theorem solve_pivot (M : Matrix ι E ℤ) (J : ι → E) (d : ℕ)
    (hne : (M.submatrix id J).det ≠ 0) (hle : (M.submatrix id J).det.natAbs ≤ d)
    (b : ι → ℤ) : ∃ u, M *ᵥ u = (d.factorial : ℤ) • b := by
  let A := M.submatrix id J
  have hd : A.det ∣ (d.factorial : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_factorial (Int.natAbs_pos.mpr hne) hle
  obtain ⟨k, hk⟩ := hd
  let v := A.adjugate *ᵥ (k • b)
  have hv : A *ᵥ v = (d.factorial : ℤ) • b := by
    unfold v
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, hk, mul_smul]
  refine ⟨∑ j, Pi.single (J j) (v j), ?_⟩
  rw [← hv, mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

theorem fullGains_of_pivot {N h r : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (J : Fin h ⊕ Fin r → Fin N) (d : ℕ)
    (hne : ((fromRows T W).submatrix id J).det ≠ 0)
    (hle : ((fromRows T W).submatrix id J).det.natAbs ≤ d) :
    FullGains T W d := by
  intro z
  obtain ⟨u, hu⟩ := solve_pivot (fromRows T W) J d hne hle (Sum.elim 0 z)
  rw [fromRows_mulVec] at hu
  refine ⟨u, ?_, ?_⟩
  · funext i
    simpa using congrFun hu (.inl i)
  · funext i
    exact congrFun hu (.inr i)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Unconditional exact pricing for one additional row on a TU system -/


/-! # Fixed parameters for a supplied TU comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap

theorem singleSplitting :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ d : ℕ, 0 < d → TUSplitting 1 d := by
  intro d hd
  refine ⟨d,hd,?_⟩
  intro n h r T W hr tu full _ bound
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · intro u _ hn
    exact (hn (Subsingleton.elim _ _)).elim
  exact singleGain T W tu full bound

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From a pair of complements to a comparison panel -/


/-! # Size and correctness of the two complements

For a nonregular comparison we first compute a chart for its own
space. This bounds the branch entries even if its given rows are
large. Its original presentation is used for the factor calls.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {F : Comparison} {E : Encoding} {D g k j r q : ℕ} {z : Value}
    {U : Matrix (Fin F.h) (Fin F.n) ℤ} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {W : Matrix (Fin r) (Fin F.n) ℤ} {K : Matrix (Fin q) (Fin F.n) ℤ}

def capJoint (D k : ℕ) := jointBound D k * D

def capStack (D k : ℕ) := max D (capJoint D k * (D * (capJoint D k).factorial^k))

def maxEntry (C : ℕ) := C.factorial*C

def package (F : Comparison) (z : Value) (P : Matrix (Fin j) (Fin F.n) ℤ)
    (W : Matrix (Fin r) (Fin F.n) ℤ) : Gain.Panel :=
  ⟨⟨F.n,F.h,r,F.L,F.T,W,0,0,0,z⟩,F.p,j,F.H,F.b,P⟩

theorem Close.capJoint_le (h : F.Close E D g k z) : rho F.joint ≤ capJoint D k := by
  have le := (max_le_iff.mp (Intersection.distanceBound _ _ _ h.near)).2
  exact le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.cap) h.small)

theorem Close.few (h : F.Close E D g k z) (hu : rowSpace U = rowSpace F.T)
    (hp : Additional F.H U P) :
    j ≤ k := by
  have hi : Presents F.H (rowSpace F.H) := ⟨h.full,rfl⟩
  have he : Presents (stack F.H P) (rowSpace F.H ⊔ rowSpace F.T) := ⟨hp.full,by rw [hp.span,hu]⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace F.H) (rowSpace F.T)
  have hn := h.near
  unfold Binary.distance at hn
  have := hi.dim
  have := he.dim
  omega

theorem Close.fewGains (h : F.Close E D g k z) (hs : rowSpace K = F.joint)
    (hw : Additional F.T K W) :
    r ≤ k := by
  have hi : Presents F.T (rowSpace F.T) := ⟨h.basis,rfl⟩
  have he : Presents (stack F.T W) (rowSpace F.H ⊔ rowSpace F.T) :=
    ⟨hw.full,by rw [hw.span,hs,sup_eq_right.mpr (show rowSpace F.T ≤ F.joint from le_sup_right)]; rfl⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace F.H) (rowSpace F.T)
  have hn := h.near
  unfold Binary.distance at hn
  have := hi.dim
  have := he.dim
  omega

theorem Close.valid (h : F.Close E D g k z) (hu : rowSpace U = rowSpace F.T)
    (he : ∀ a i, |U a i| ≤ (maxEntry D : ℤ))
    (hp : Additional F.H U P) (hs : rowSpace K = F.joint) (hw : Additional F.T K W) :
    (F.package z P W).Valid k (maxEntry D) := by
  refine ⟨h.few hu hp,?_,hp.full,fun x ↦ ?_⟩
  · obtain ⟨s,rfl⟩ := hp.selected
    exact fun i j ↦ he (s i) j
  change Fin F.n → ℤ at x
  change stack F.H P *ᵥ x = 0 ↔ F.T *ᵥ x = 0 ∧ W *ᵥ x = 0
  have eq : rowSpace (stack F.H P) = rowSpace F.T ⊔ rowSpace W := by
    rw [← Complement.stack_space,hw.span,hs,sup_eq_right.mpr
      (show rowSpace F.T ≤ F.joint from le_sup_right),hp.span,hu]
    rfl
  constructor
  · intro hx
    exact ⟨int_combined_kernel_mono (le_sup_left.trans (eq.ge.trans le_sup_left)) hx hx,
      int_combined_kernel_mono (le_sup_right.trans (eq.ge.trans le_sup_left)) hx hx⟩
  exact fun hx ↦ int_combined_kernel_mono eq.le hx.1 hx.2

end GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

end

/-! # Uniform splitting and full gains from a scaled chart -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap

/-- Apply splitting in the saturated presentation and transport both
conclusions along the equality of the top row spaces. -/
theorem scaledEffects :
    open Finset Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ (F : Family) (D C a k d : ℕ), 0 < a → D ≤ d → C * (D * a^k) ≤ d →
      ClassSplitting F k d → ∃ B : ℕ, 0 < B ∧
      ∀ {N h q r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
        (W : Matrix (Fin r) (Fin N) ℤ),
        LinearIndependent ℚ (overQ T).row → rho (rowSpace T) ≤ D → Fits F T →
        rowSpace T ≤ rowSpace K → Scaled K a → rho (rowSpace K) ≤ C →
        r ≤ k → Additional T K W → Splits T W B ∧ FullGains T W d := by
  intro F D C a k d ha hd limit splitting
  obtain ⟨B, pos, split⟩ := splitting
  refine ⟨B, pos, ?_⟩
  intro N h q r T K W full cap fit sub scaled cost small hw
  obtain ⟨U, top, eq, add⟩ := replaceTop full cap hw
  have joint := scaledStack U K W top (eq.le.trans sub) ha scaled cost add
  have bound : C * (D * a^r) ≤ d :=
    (Nat.mul_le_mul_left C (Nat.mul_le_mul_left D (Nat.pow_le_pow_right ha small))).trans limit
  have frame : Frame U W d :=
    ⟨⟨top.pivot, fun I ↦ (top.bound I).trans hd⟩,
     ⟨joint.pivot, fun I ↦ (joint.bound I).trans bound⟩⟩
  obtain ⟨J, pivot⟩ := joint.pivot
  apply topEffects eq _ (fullGains_of_pivot U W J d pivot (frame.joint.bound J))
  apply split U W small frame
  rwa [Fits, eq]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A uniform splitting constant over all the gain branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {F : Comparison} {E : Encoding} {D g k j r q : ℕ} {z : Value}
    {U : Matrix (Fin F.h) (Fin F.n) ℤ} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {W : Matrix (Fin r) (Fin F.n) ℤ} {K : Matrix (Fin q) (Fin F.n) ℤ}

def Certified (E : Encoding) (D k B : ℕ) : Prop :=
  ∀ {N h q r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (z : Value),
    LinearIndependent ℚ (overQ T).row → rho (rowSpace T) ≤ D → E N (rowSpace T) z →
    rowSpace T ≤ rowSpace K → Scaled K (capJoint D k).factorial →
    rho (rowSpace K) ≤ capJoint D k → r ≤ k → Additional T K W →
      Splits T W B ∧ FullGains T W (capStack D k)

theorem certified {P : Family} (hD : 0 < D) (rep : Represents E P)
    (split : ∀ k d, 0 < d → ClassSplitting P k d) (k : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Certified E D k B := by
  have hd := hD.trans_le (show D ≤ capStack D k from le_max_left _ _)
  obtain ⟨B,hB,work⟩ := scaledEffects P D (capJoint D k) _ k (capStack D k)
    (Nat.factorial_pos _) (le_max_left _ _) (le_max_right _ _) (split _ _ hd)
  exact ⟨B,hB,fun T K W z full cap enc ↦ work T K W full cap (rep _ _ z enc)⟩

theorem Close.covered {B : ℕ} (h : F.Close E D g k z) (ok : Certified E D k B)
    (P : Matrix (Fin j) (Fin F.n) ℤ) (hs : rowSpace K = F.joint)
    (he : ∀ i j, |K i j| ≤ (maxEntry (capJoint D k) : ℤ))
    (hi : Scaled K (capJoint D k).factorial) (hw : Additional F.T K W) :
    (∀ i j, |W i j| ≤ (maxEntry (capJoint D k) : ℤ)) ∧
    (F.package z P W).Covers (SplitData E D k (maxEntry (capJoint D k)) g B (capStack D k))
      (maxEntry (capJoint D k)) := by
  have entry : ∀ i j, |W i j| ≤ (maxEntry (capJoint D k) : ℤ) := by
    obtain ⟨s,rfl⟩ := hw.selected
    exact fun i j ↦ he (s i) j
  have hl : rowSpace F.T ≤ rowSpace K := hs.symm ▸ (show rowSpace F.T ≤ F.joint from le_sup_right)
  have hr := h.fewGains hs hw
  have effects := ok F.T K W z h.basis h.small h.display hl hi (by rw [hs]; exact h.capJoint_le) hr hw
  exact ⟨entry,fun _ _ ht ↦ ⟨⟨h.basis,h.small,h.order,h.display⟩,
    hr,entry,ht,effects.1,effects.2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

end

/-! # Reading equations on a branch with a common pivot

The signed adjugate gives an integer vector on the selected columns.
Its extension by zero and a scaled feasible word have the same image
under the branch matrix. Their difference therefore vanishes under
each of the comparison matrices.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel.PivotRead

open Matrix
open GroupOptimization.DeltaModularIP.Shared.Normal (cols block nonsingular)

variable {D : Gain.Panel} {k L m : ℕ} (h : D.Valid k L) (v : Fin D.j → ℤ)

def scaled : Fin (D.p + D.j) → ℤ :=
  IP.Lattice.numerator (block h.full) *ᵥ D.rhs v

def recover (R : Matrix (Fin m) (Fin D.J.n) ℤ) (i : Fin m) : ℤ :=
  ((R.submatrix id (cols h.full)) *ᵥ scaled h v) i / ((block h.full).det.natAbs : ℤ)

private theorem extend (R : Matrix (Fin m) (Fin D.J.n) ℤ) :
    R *ᵥ (∑ j, Pi.single (cols h.full j) (scaled h v j)) =
      (R.submatrix id (cols h.full)) *ᵥ scaled h v := by
  rw [mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

theorem recover_eq (R : Matrix (Fin m) (Fin D.J.n) ℤ)
    (hr : ∀ z, D.A *ᵥ z = 0 → R *ᵥ z = 0)
    (x : Fin D.J.n → ℤ) (hx : D.A *ᵥ x = D.rhs v) :
    recover h v R = R *ᵥ x := by
  let z : Fin D.J.n → ℤ := ∑ j, Pi.single (cols h.full j) (scaled h v j)
  let d : ℤ := (block h.full).det.natAbs
  have hd : d ≠ 0 := by
    unfold d
    exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h.full)
  have hz : D.A *ᵥ z = d • D.rhs v := by
    rw [extend]
    change block h.full *ᵥ scaled h v = _
    rw [scaled, mulVec_mulVec, IP.Lattice.numerator, Matrix.mul_smul, mul_adjugate,
      smul_smul, Int.sign_mul_self, smul_mulVec, one_mulVec]
  have he := hr (z - d • x) (by rw [mulVec_sub, hz, mulVec_smul, hx, sub_self])
  rw [mulVec_sub, sub_eq_zero, mulVec_smul, extend] at he
  funext i
  rw [recover, he, Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ hd

def clip (b : ℕ) (t : Fin m → ℤ) (i : Fin m) : ℤ :=
  max (-(b : ℤ)) (min (b : ℤ) (t i))

/-- Clipping keeps even an inconsistent branch within the gain budget.
It changes no reading that can be witnessed by a binary word. -/
theorem correct (M : ℕ) (hw : ∀ a j, |D.J.W a j| ≤ (M : ℤ)) :
    D.Reads M v (recover h v D.J.T) (clip (D.J.n * M) (recover h v D.J.W)) := by
  constructor
  · intro a
    rw [clip, abs_le]
    omega
  intro x hh hp hb
  have hx : D.A *ᵥ x = D.rhs v := by rw [D.mul_A, hh, hp, rhs]
  have ht := recover_eq h v D.J.T (fun z hz ↦ ((h.same z).mp hz).1) x hx
  have hg := recover_eq h v D.J.W (fun z hz ↦ ((h.same z).mp hz).2) x hx
  refine ⟨ht.symm, ?_⟩
  let I : Box D.J.n := ⟨0, 1, fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩⟩
  have hi : I.Contains x := by
    intro j
    change 0 ≤ x j ∧ x j ≤ 1
    have := hb j
    omega
  funext a
  have ha := abs_le.mp (hi.gain_le hw a)
  rw [hg, clip, min_eq_right ha.2, max_eq_right ha.1]

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel.PivotRead

end

/-! # Computing the two panel readings with integer division -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel.PivotRead

open Matrix GroupSFM GroupSFM.Machine
open GroupOptimization.DeltaModularIP.Shared.Normal (cols block nonsingular rank)

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

private theorem divide {d : Ω → ℕ} {z : ∀ i, Fin (m i) → ℤ}
    (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    ISP E (fun i ↦ .integerVector (fun a ↦ z i a / (d i : ℤ))) := by
  have den : SP E (fun i ↦ .heights fun _ : Fin (m i) ↦ (d i : ℤ)) := by
    refine hz.len.vector fun _ l _ ↦ ?_
    exact (hd.pull l).congr fun _ ↦ by simp
  have pair := hz.divArrayPass den hs fun i _ ↦ by exact_mod_cast pos i
  exact pair.share hs fun _ l h ↦ h.fst.integer (l.silent hs)

theorem clipCode {t : ∀ i, Fin (m i) → ℤ} (M : ℕ)
    (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .integerVector (t i))) :
    SP E (fun i ↦ .integerVector (clip (n i * M) (t i))) := by
  have cap := (hn.mul (Run.const E M)).castQ
  refine ht.len.vector fun _ l j ↦ ?_
  have b := cap.pull l
  exact (b.negQ.maxQ (b.minQ ((ht.pull l).entry j))).congr fun i ↦ by
    simp [clip]

variable {D : Ω → Gain.Panel} {k L : ℕ} (h : ∀ i, (D i).Valid k L)
  {v : ∀ i, Fin (D i).j → ℤ}

theorem stack (hh : SP E (fun i ↦ .integerMatrix (D i).H))
    (hp : SP E (fun i ↦ .integerMatrix (D i).P)) :
    SP E (fun i ↦ .integerMatrix (D i).A) :=
  Run.concat (U := fun i ↦ Fin (D i).J.n → ℤ)
    (encode := fun _ ↦ Value.integerVector)
    (x := fun i ↦ (D i).H) (y := fun i ↦ (D i).P) hh hp

/-- Use the branch matrix's greedy column order for the sign-corrected
adjugate and for both reading matrices. -/
theorem readCode (hs : ∀ i, E.oracle i = silent)
    (hn : SP E (fun i ↦ .idx (D i).J.n))
    (ha : SP E (fun i ↦ .mat (overQ (D i).A)))
    (hb : SP E (fun i ↦ .integerVector ((D i).rhs (v i))))
    (ht : SP E (fun i ↦ .mat (overQ (D i).J.T)))
    (hw : SP E (fun i ↦ .mat (overQ (D i).J.W))) :
    ISP E (fun i ↦ .pair (.integerVector (recover (h i) (v i) (D i).J.T))
      (.integerVector (recover (h i) (v i) (D i).J.W))) := by
  have tr := ha.transposed hn
  have order := tr.greedyOrder tr.len.empty (fun i ↦ rank (h i).full)
  have pivot : SP E (fun i ↦ .mat (overQ (block (h i).full))) := ha.pickColumns order
  let inverse := fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (h i).full)
  have inv := pivot.integerInverse inverse
  have pos := fun i ↦ (inverse i).pos
  have y := inv.snd.matrixVecZ hb
  have t : SP E (fun i ↦ .integerMatrix ((D i).J.T.submatrix id (cols (h i).full))) :=
    ht.pickColumns order
  have w : SP E (fun i ↦ .integerMatrix ((D i).J.W.submatrix id (cols (h i).full))) :=
    hw.pickColumns order
  exact (divide hs inv.fst pos (t.matrixVecZ y)).pair
    (divide hs inv.fst pos (w.matrixVecZ y))

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel.PivotRead

end

/-! # Uniform branch readings for a supplied comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open GroupSFM GroupSFM.Machine TrimodularIP.Margin PivotRead

/-- Both targets come from the same branch request. Clipping is applied
only to the gain target and preserves every feasible binary reading. -/
theorem readsCode {Ω : Type} {D : Ω → Gain.Panel}
    {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {src : Ω → Value}
    {v : ∀ i, Fin (D i).j → ℤ} {k L : ℕ} (M : ℕ) (h : ∀ i, (D i).Valid k L)
    (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ))
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (target : Binary src (fun i ↦ .integerVector (v i))) :
    ∃ (f : ∀ i, Fin (D i).J.h → ℤ) (t : ∀ i, Fin (D i).J.r → ℤ),
      Binary src (fun i ↦ .pair (.integerVector (f i)) (.integerVector (t i))) ∧
      ∀ i, (D i).Reads M (v i) (f i) (t i) := by
  refine ⟨_, _, ?_, fun i ↦ correct (h i) (v i) M (hw i)⟩
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  refine Binary.integer seed (arg.pair target) fun E hs g ↦ ?_
  have hn := g.fst.fst.snd.snd.len
  have data := g.fst.fst.fst
  have rows := g.fst.snd
  have ha := Panel.PivotRead.stack (D := D) rows.fst rows.snd.snd
  have hb := rows.snd.fst.appendHeights g.snd
  have both := readCode (v := v) h hs hn ha hb data.snd.snd.snd.snd.fst data.snd.fst.fst
  exact both.share hs fun _ l pair ↦
    (pair.fst.both (clipCode M (hn.pull l) pair.snd)).integer (l.silent hs)

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

end

/-! # Reading both block targets from the original equations

Use a panel without additional branch rows. Both blocks are read at
one pivot, without clipping either reading. Correctness is needed
only when the original right side has an integral preimage.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Matrix Cap GroupSFM GroupSFM.Machine TrimodularIP.Margin Panel.PivotRead

private def reader (J : Base) (A : Duo J.n) : Panel :=
  ⟨⟨J.n, (A.part false).h, (A.part true).h, J.L,
    (A.part false).T, (A.part true).T, 0, 0, 0, J.extra⟩,
    J.h, 0, J.T, J.f, 0⟩

private theorem reader_matrix (J : Base) (A : Duo J.n) : (reader J A).A = J.T := by
  ext i j
  exact congrFun (Fin.append_left J.T (0 : Fin 0 → Fin J.n → ℤ) i) j

private theorem reader_rhs (J : Base) (A : Duo J.n) : (reader J A).rhs 0 = J.f :=
  funext fun i ↦ Fin.append_left J.f (0 : Fin 0 → ℤ) i

private theorem reader_valid {J : Base} {A : Duo J.n}
    (full : LinearIndependent ℚ (overQ J.T).row) (space : rowSpace J.T = A.space) :
    (reader J A).Valid 0 0 := by
  refine ⟨le_rfl, fun a ↦ Fin.elim0 a, ?_, ?_⟩
  · rw [reader_matrix]
    exact full
  intro x
  rw [reader_matrix]
  constructor
  · intro hx
    exact ⟨int_combined_kernel_mono ((le_sup_left.trans space.ge).trans le_sup_left) hx hx,
      int_combined_kernel_mono ((le_sup_right.trans space.ge).trans le_sup_left) hx hx⟩
  · exact fun h ↦ int_combined_kernel_mono space.le h.1 h.2

theorem targets {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {A : ∀ i, Duo (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (space : ∀ i, rowSpace (J i).T = (A i).space)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input)) :
    ∃ u : ∀ i d, Fin ((A i).part d).h → ℤ,
      (∀ d, Binary src (fun i ↦ .integerVector (u i d))) ∧
      ∀ i (x : Fin (J i).n → ℤ), (J i).T *ᵥ x = (J i).f →
        ∀ d, ((A i).part d).T *ᵥ x = u i d := by
  let D := fun i ↦ reader (J i) (A i)
  have h : ∀ i, (D i).Valid 0 0 := fun i ↦ reader_valid (full i) (space i)
  let u := fun i d ↦ Panel.PivotRead.recover (h i) 0 ((A i).part d).T
  have both : Binary src (fun i ↦ .pair (.integerVector (u i false))
      (.integerVector (u i true))) := by
    refine Binary.integer arg.fst (arg.snd.fst.pair parts) fun E hs g ↦ ?_
    have ha : SP E (fun i ↦ .integerMatrix (D i).A) :=
      g.fst.fst.congr fun i ↦ congrArg Value.integerMatrix (reader_matrix (J i) (A i)).symm
    have hb : SP E (fun i ↦ .integerVector ((D i).rhs 0)) :=
      g.fst.snd.congr fun i ↦ congrArg Value.integerVector (reader_rhs (J i) (A i)).symm
    exact readCode (v := fun _ ↦ 0) h hs g.snd.fst.len ha hb
      g.snd.snd.fst.fst g.snd.snd.snd.fst
  refine ⟨u, ?_, ?_⟩
  · rintro (_ | _)
    · exact both.fst
    · exact both.snd
  intro i x hx d
  have hz : (D i).A *ᵥ x = (D i).rhs 0 := by
    unfold D
    rw [reader_matrix, reader_rhs]
    exact hx
  refine (recover_eq (h i) 0 ((A i).part d).T ?_ x hz).symm
  intro z hzero
  cases d
  · exact (((h i).same z).mp hzero).1
  · exact (((h i).same z).mp hzero).2

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

end

/-! # Computing the constant offset of the signed readings

The rows of the projection belong to the equation space, so their
readings are fixed on the entire fiber. Both inputs to the block reader
use this same projection. Its column count is the row count of the
incidence matrix, available even when the left inverse has no rows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix Cap GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n : Ω → ℕ}

private def offsetBlocks {N : ℕ} (B : Chart N) : Duo N :=
  ⟨fun _ ↦ false, fun _ ↦ ⟨N, B.proj, .bit false⟩⟩

private theorem offsetInput {E : Env Ω} {B : ∀ i, Chart (n i)}
    (info : SP E (fun i ↦ (B i).input)) :
    SP E (fun i ↦ (offsetBlocks (B i)).input) := by
  have a : SP E (fun i ↦ .mat (overQ (B i).A)) := info.fst
  have r : SP E (fun i ↦ .mat (overQ (B i).R)) := info.snd
  have one := a.len.identityMatrix
  have prod := a.matrixMul r a.len
  have diff : SP E (fun i ↦ .mat (1 - overQ (B i).A * overQ (B i).R)) := by
    refine a.len.vec fun _ l j ↦ (a.len.pull l).vector fun _ t k ↦ ?_
    exact ((((one.pull l).line j).pull t).entry k).subQ
      ((((prod.pull l).line j).pull t).entry k)
  have mat : SP E (fun i ↦ .mat (overQ (B i).proj)) := by
    refine diff.congr fun i ↦ congrArg Value.mat ?_
    unfold Chart.proj overQ
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact map_sub _
  have block := mat.both (Run.no E)
  exact (a.len.vec fun D _ _ ↦ Run.no D).both (block.both block)

theorem offsetCode {src : Ω → Value} {J : Ω → Base}
    {B : ∀ i, Chart (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (space : ∀ i, rowSpace (J i).T = rowSpace (B i).proj)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (extra : Binary src (fun i ↦ (B i).input)) :
    ∃ z : ∀ i, Fin (J i).n → ℤ, Binary src (fun i ↦ .integerVector (z i)) ∧
      ∀ i x, (J i).T *ᵥ x = (J i).f → (B i).proj *ᵥ x = z i := by
  have parts := Binary.map arg.fst extra fun _ h ↦ offsetInput (B := B) h
  have same (i) : rowSpace (J i).T = (offsetBlocks (B i)).space := by
    simp only [Duo.space, offsetBlocks, sup_idem, space i]
  obtain ⟨u,code,ok⟩ := Duo.targets full same arg parts
  exact ⟨fun i ↦ u i false, code false, fun i x h ↦ ok i x h false⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Moving to the boundary of a nonnegative orthant

Orient a kernel vector for subtraction so that its price is nonnegative
and some coordinate decreases. If one orientation has no decreasing
coordinate, nonnegative prices allow us to take the other orientation.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.AbsoluteBasic

open Matrix Finset

variable {J : Type} {N : ℕ} {A : Matrix J (Fin N) ℝ} {x c w : Fin N → ℝ}

def nz (x : Fin N → ℝ) := univ.filter fun i ↦ x i ≠ 0

@[simp] theorem mem_nz {i : Fin N} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

private theorem orient (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, x i = 0 → w i = 0)
    (hk : A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v, (∀ i, x i = 0 → v i = 0) ∧ A *ᵥ v = 0 ∧ 0 ≤ c ⬝ᵥ v ∧ ∃ i, 0 < v i := by
  by_cases good : 0 ≤ c ⬝ᵥ w ∧ ∃ i, 0 < w i
  · exact ⟨w,hs,hk,good⟩
  refine ⟨-w,fun i hi ↦ by simp [hs i hi],by rw [mulVec_neg,hk,neg_zero],?_,?_⟩
  · rw [dotProduct_neg,neg_nonneg]
    by_contra! hp
    apply good
    refine ⟨hp.le,?_⟩
    by_contra! no
    exact hp.not_ge (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc i) (no i))
  by_contra! no
  have pos (i) : 0 ≤ w i := by simpa using no i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact good ⟨sum_nonneg fun i _ ↦ mul_nonneg (hc i) (pos i),i,
    lt_of_le_of_ne (pos i) (Ne.symm hi)⟩

private theorem first_zero (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, x i = 0 → w i = 0)
    (hp : ∃ i, 0 < w i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x - t • w) i) ∧ nz (x - t • w) ⊂ nz x := by
  let D := univ.filter fun i ↦ 0 < w i
  obtain ⟨j,hj⟩ := hp
  obtain ⟨i,hi,hm⟩ := D.exists_min_image (fun i ↦ x i / w i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hw := (mem_filter.mp hi).2
  have hne : x i ≠ 0 := fun h ↦ hw.ne' (hs i h)
  have ht := div_pos (lt_of_le_of_ne (hx i) hne.symm) hw
  refine ⟨_,ht,?_,?_,?_⟩
  · intro k
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg]
    by_cases hk : 0 < w k
    · exact (le_div_iff₀ hk).mp (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hk)).trans (hx k)
  · intro k hk
    exact mem_nz.mpr fun h ↦ (mem_nz.mp hk) (by simp [hs k h,h])
  intro sub
  exact (mem_nz.mp (sub (mem_nz.mpr hne))) (by simp [div_mul_cancel₀ _ hw.ne'])

theorem reduce (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, x i = 0 → w i = 0)
    (hk : A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧ nz y ⊂ nz x := by
  obtain ⟨v,hv,ker,le,pos⟩ := orient hc hs hk hn
  obtain ⟨t,ht,hy,sub⟩ := first_zero hx hv pos
  refine ⟨_,hy,?_,?_,sub⟩
  · rw [mulVec_sub,mulVec_smul,ker,smul_zero,sub_zero]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_le_self _ (mul_nonneg ht.le le)

end GroupOptimization.DeltaModularIP.Shared.Gain.AbsoluteBasic

end
