import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddProgress

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

omit [Fintype E] in
theorem chartsAndSmallBases_aux_valid (L : RationalSpace E) (Φ : Matrix E (Fin s) ℤ)
    (I : Fin s ↪ E) (hΦ : IntegralBasis Φ L) (hI : BasisSet L (Set.range I)) :
    ((overQ Φ).submatrix I id).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.mulVec_injective_iff]
  have hr : LinearMap.range (overQ Φ).mulVecLin = L := by rw [range_mulVecLin, hΦ.2]
  have hm (x) : overQ Φ *ᵥ x ∈ L := hr.le ⟨x, rfl⟩
  intro x y h
  apply Matrix.mulVec_injective_iff.mpr hΦ.1
  apply congrArg Subtype.val (hI.1 (a₁ := ⟨_, hm x⟩) (a₂ := ⟨_, hm y⟩) ?_)
  funext j
  obtain ⟨j, i, rfl⟩ := j
  exact congrFun h i

theorem chartsAndSmallBases_aux_chart (L : RationalSpace E) (Φ : Matrix E (Fin s) ℤ)
    (I : Fin s → E) (hΦ : IntegralBasis Φ L) (hI : ((overQ Φ).submatrix I id).det ≠ 0) :
    Chart L I (overQ Φ * ((overQ Φ).submatrix I id)⁻¹) := by
  let X := overQ Φ
  let P := X.submatrix I id
  have ident : (X * P⁻¹).submatrix I id = 1 := by
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    exact mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hI)
  have hi : LinearIndependent ℚ (X * P⁻¹).col :=
    (GroupConstrainedIP.MinorBounds.independent_iff_square _).mpr ⟨I, by rw [ident, det_one]; exact one_ne_zero⟩
  refine ⟨⟨hi, ?_⟩, ident⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← range_mulVecLin, ← hΦ.2, ← range_mulVecLin]
    rintro _ ⟨x, rfl⟩
    exact ⟨P⁻¹ *ᵥ x, mulVec_mulVec x X P⁻¹⟩
  · rw [finrank_span_eq_card hi, ← hΦ.2, finrank_span_eq_card hΦ.1]

omit [Fintype E] in
theorem chartsAndSmallBases_aux_read (L : RationalSpace E) (I : Fin s → E)
    (X : Matrix E (Fin s) ℚ) (h : Chart L I X) {x : E → ℚ} (hx : x ∈ L) :
    X *ᵥ (x ∘ I) = x := by
  have hr : LinearMap.range X.mulVecLin = L := by rw [range_mulVecLin, h.1.2]
  obtain ⟨v, rfl⟩ := hr.ge hx
  have he : X.mulVecLin v ∘ I = v := by
    change X.submatrix I id *ᵥ v = v
    rw [h.2, one_mulVec]
  rw [he, mulVecLin_apply]

theorem chartsAndSmallBases_aux_ratio (Φ : Matrix E (Fin s) ℤ)
    (I : Fin s → E) (hI : ((overQ Φ).submatrix I id).det ≠ 0) :
    let X := overQ Φ * ((overQ Φ).submatrix I id)⁻¹
    π Φ I ≠ 0 ∧ ∀ i j, (π Φ I : ℚ) * X j i = π Φ (Function.update I i j) := by
  intro X
  let H := Φᵀ
  let M := overQ H
  let P := M.submatrix id I
  have hc (J : Fin s → E) : ((Φ.submatrix J id).det : ℚ) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    exact (det_transpose ((overQ Φ).submatrix J id)).symm
  have nz : P.det ≠ 0 := by
    change ((overQ Φ).submatrix I id)ᵀ.det ≠ 0
    rwa [det_transpose]
  have hd (J : Fin s → E) : (content H : ℤ) * π Φ J = (Φ.submatrix J id).det := by
    apply Int.mul_ediv_cancel'
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    have h := Cap.content_dvd H J
    rw [Cap.magnitude, show H.submatrix id J = (Φ.submatrix J id)ᵀ from rfl, det_transpose] at h
    exact h
  have hn : (content H : ℤ) * π Φ I ≠ 0 := by
    rw [hd, ← Int.cast_ne_zero (α := ℚ), hc]
    exact nz
  refine ⟨right_ne_zero_of_mul hn, ?_⟩
  intro i j
  have hx : Xᵀ = P⁻¹ * M := by
    unfold X
    rw [transpose_mul, transpose_nonsing_inv]
    rfl
  have rep : P.updateCol i (M.col j) = M.submatrix id (Function.update I i j) := by
    ext a b
    simp only [updateCol_apply, P, submatrix_apply, Function.update_apply, id_eq, col_apply]
    split <;> rfl
  have adj : (P.adjugate * M) i j = (M.submatrix id (Function.update I i j)).det := by
    change (P.adjugate *ᵥ M.col j) i = _
    rw [← cramer_eq_adjugate_mulVec, cramer_apply, rep]
  apply mul_left_cancel₀ (Int.cast_ne_zero (α := ℚ) |>.mpr (left_ne_zero_of_mul hn))
  change ((content H : ℤ) : ℚ) * ((π Φ I : ℚ) * Xᵀ i j) = _
  rw [← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, hd, hd, hc, hc, hx, inv_def,
    Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ nz, one_mul, adj]

theorem chartsAndSmallBases_aux_small (L : RationalSpace E) (Φ : Matrix E (Fin s) ℤ)
    (I : Fin s → E) (hΦ : IntegralBasis Φ L) (hI : ((overQ Φ).submatrix I id).det ≠ 0) :
    let X := overQ Φ * ((overQ Φ).submatrix I id)⁻¹
    ∃ A : Matrix E (Fin s) ℤ, overQ A = (π Φ I : ℚ) • X ∧ EntriesAtMost A (μ L) := by
  intro X
  let A : Matrix E (Fin s) ℤ := Matrix.of fun j i ↦ π Φ (Function.update I i j)
  refine ⟨A, ?_, ?_⟩
  · ext j i
    exact ((chartsAndSmallBases_aux_ratio Φ I hI).2 i j).symm
  · intro j i
    change (π Φ (Function.update I i j)).natAbs ≤ μ L
    rw [natAbs_π]
    exact ((integralBasis_iff Φ L).mp hΦ).atMost_iff.mp (Cap.rho_le_iff.mp le_rfl) _

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

private theorem chartsAndSmallBases_aux_scale {Ω : Type} {F : Env Ω} {p n : Ω → ℕ}
    {X : ∀ u, Matrix (Fin (n u)) (Fin (p u)) ℚ} (D : ℕ)
    (hx : SP F (fun u ↦ .mat (X u))) (hp : SP F (fun u ↦ .idx (p u)))
    (hex : ∀ u, ∃ t : ℤ, t ≠ 0 ∧ t.natAbs ≤ D ∧
      ∃ Y : Matrix (Fin (n u)) (Fin (p u)) ℤ, overQ Y = (t : ℚ) • X u ∧ EntriesAtMost Y D) :
    ∃ (t : Ω → ℕ) (Y : ∀ u, Matrix (Fin (n u)) (Fin (p u)) ℤ),
      SP F (fun u ↦ .rat (t u)) ∧ SP F (fun u ↦ .integerMatrix (Y u)) ∧
      ∀ u, 0 < t u ∧ t u ≤ D ∧ overQ (Y u) = (t u : ℚ) • X u ∧ EntriesAtMost (Y u) D := by
  let test := fun u (t : Fin D) ↦ ∀ i j, ∃ m : Fin (D+D+1),
    ((t.val : ℚ) + 1) * X u i j = (m.val : ℚ) - D
  have works (u) : ∃ t, test u t := by
    obtain ⟨t, ht, hb, Y, hy, bound⟩ := hex u
    refine ⟨⟨t.natAbs - 1, by omega⟩, ?_⟩
    intro i j
    have eq : (Y i j : ℚ) = t * X u i j := congrArg (fun M ↦ M i j) hy
    have hv := bound i j
    have h : ∃ a : ℤ, a.natAbs ≤ D ∧ ((t.natAbs : ℕ) : ℚ) * X u i j = a := by
      rcases le_total 0 t with hn | hn
      · refine ⟨Y i j, hv, ?_⟩
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hn, eq]
      · refine ⟨-Y i j, by simpa, ?_⟩
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hn, Int.cast_neg,
          Int.cast_neg, eq, neg_mul]
    obtain ⟨a, ha, he⟩ := h
    refine ⟨⟨(a + D).toNat, by omega⟩, ?_⟩
    change ((↑(t.natAbs - 1) : ℚ) + 1) * X u i j = ((a + D).toNat : ℚ) - D
    rw [show ((↑(t.natAbs - 1) : ℚ) + 1) = t.natAbs by exact_mod_cast (show t.natAbs - 1 + 1 = t.natAbs by omega), he]
    exact_mod_cast (show a = (↑(a + D).toNat : ℤ) - D by omega)
  have hpick : SP F (fun u ↦ .idx (pick (works u)).val) := by
    refine (Run.const F D).selectIndex (R := test) works fun V l ht ↦ ?_
    refine (hx.len.pull l).all fun W k hi ↦ ?_
    refine (hp.pull (k.trans l)).all fun H b hj ↦ ?_
    have a := (((hx.pull (k.trans l)).line hi).pull b).entry hj
    have t := ((ht.pull (b.trans k)).castQ.addQ (Run.oneQ H)).mulQ a
    refine (Run.const H (D+D+1)).any fun G c hm ↦ ?_
    exact (t.pull c).eqQ (hm.castQ.subQ (Run.const G D).castQ)
  let t := fun u ↦ (pick (works u)).val + 1
  have ht : SP F (fun u ↦ .rat (t u)) := (hpick.add (Run.const F 1)).castQ
  have aux (u) : ∃ Y : Matrix (Fin (n u)) (Fin (p u)) ℤ,
      overQ Y = (t u : ℚ) • X u ∧ EntriesAtMost Y D := by
    choose m hm using (show test u (pick (works u)) from pick_spec (works u))
    let Y := Matrix.of fun i j ↦ ((m i j).val : ℤ) - D
    refine ⟨Y, ?_, ?_⟩
    · ext i j
      simp only [overQ, Y, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
        Int.cast_sub, Int.cast_natCast, Matrix.smul_apply, smul_eq_mul, t, Nat.cast_add,
        Nat.cast_one, hm]
    · intro i j
      change (((m i j).val : ℤ) - D).natAbs ≤ D
      have := (m i j).isLt
      omega
  choose Y hy hb using aux
  refine ⟨t, Y, ht, ?_, fun u ↦ ⟨Nat.succ_pos _, (pick (works u)).isLt, hy u, hb u⟩⟩
  exact (hx.matrixScale ht).congr fun u ↦ congrArg Value.mat (hy u).symm

private theorem chartsAndSmallBases_aux_cast {p : ℕ} (I : Fin p → Fin n)
    (Y : Matrix (Fin n) (Fin p) ℤ) (t : ℕ) :
    overQ ((t : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
      Y * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix I id) =
    (t : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
      overQ Y * (1 : Matrix (Fin n) (Fin n) ℚ).submatrix I id := by
  ext i j
  simp only [overQ, Matrix.map_apply, Int.coe_castRingHom, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, submatrix_apply, Matrix.one_apply]
  simp

private theorem chartsAndSmallBases_aux_eqns {n p D : ℕ}
    (L : RationalSpace (Fin n)) (I : Fin p → Fin n) (X : Matrix (Fin n) (Fin p) ℚ)
    (hc : Chart L I X) (t : ℕ) (Y : Matrix (Fin n) (Fin p) ℤ) (ht : 0 < t) (hb : t ≤ D)
    (hy : overQ Y = (t : ℚ) • X) (he : EntriesAtMost Y D) :
    let R := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix I id
    let Q := (t : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Y * R
    IntegralBasis Y L ∧ kernel Q = L ∧ EntriesAtMost Q D := by
  intro R Q
  have nz : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr : LinearMap.range X.mulVecLin = L := by rw [range_mulVecLin, hc.1.2]
  have hi : LinearIndependent ℚ (overQ Y).col := by
    rw [hy]
    exact hc.1.1.units_smul (fun _ ↦ Units.mk0 _ nz)
  refine ⟨⟨hi, ?_⟩, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_le
    · rw [← range_mulVecLin, hy]
      rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, smul_mulVec]
      exact L.smul_mem _ (hr.le ⟨x, rfl⟩)
    · rw [finrank_span_eq_card hi, ← hc.1.2, finrank_span_eq_card hc.1.1]
  · have eq : overQ Q = (t : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - overQ Y * overQ R := by
      have hR : overQ R = (1 : Matrix (Fin n) (Fin n) ℚ).submatrix I id := by
        ext i j
        simp [R, overQ, Matrix.one_apply]
      rw [hR]
      exact chartsAndSmallBases_aux_cast I Y t
    ext x
    have readR : overQ R *ᵥ x = x ∘ I := by
      ext i
      simp [overQ, R, mulVec, dotProduct, Matrix.one_apply]
    rw [kernel, LinearMap.mem_ker, mulVecLin_apply, eq, hy, sub_mulVec, smul_mulVec,
      one_mulVec, ← mulVec_mulVec, readR, smul_mulVec, sub_eq_zero, smul_right_inj nz]
    exact ⟨fun h ↦ h.symm ▸ (show X *ᵥ (x ∘ I) ∈ L from hr.le ⟨_, rfl⟩),
      fun h ↦ (chartsAndSmallBases_aux_read L I X hc h).symm⟩
  · have inj : Function.Injective I := by
      intro i j hij
      by_contra hn
      have h : (X.submatrix I id).det = 0 := det_zero_of_row_eq hn (by ext; simp [hij])
      simp [hc.2] at h
    intro i j
    by_cases hj : j ∈ Set.range I
    · obtain ⟨k, rfl⟩ := hj
      have entry (i) : (Y * R) i (I k) = Y i k := by
        simp [Matrix.mul_apply, R, Matrix.one_apply, inj.eq_iff]
      have piv (l : Fin p) : Q (I l) (I k) = 0 := by
        have e : (Y (I l) k : ℚ) = (t : ℚ) * X (I l) k := congrArg (fun M ↦ M (I l) k) hy
        have hx : X (I l) k = if l = k then 1 else 0 := by
          change X.submatrix I id l k = _
          rw [hc.2, Matrix.one_apply]
        apply Int.cast_injective (α := ℚ)
        simp only [Q, Matrix.sub_apply, entry, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        simp [e, hx, inj.eq_iff]
      by_cases h : i = I k
      · simp [h, piv]
      · simp only [Q, Matrix.sub_apply, entry, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        simpa [h] using he i k
    · have entry : (Y * R) i j = 0 := by
        have h (k) : I k ≠ j := fun e ↦ hj ⟨k, e⟩
        simp [Matrix.mul_apply, R, h]
      simp only [Q, Matrix.sub_apply, entry, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split <;> simp [hb]

variable {Ω : Type} {F : Env Ω} {n p : Ω → ℕ}

/-- Compute a chart of the row space, then clear it with a tested multiplier. -/
theorem chartsAndSmallBases_aux_rows {D : ℕ}
    {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
    (hn : SP F (fun i ↦ .idx (n i))) (data : SP F (fun i ↦ .integerMatrix (H i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (bound : ∀ i, μ (row (H i)) ≤ D) :
    ∃ (Y : ∀ i, Matrix (Fin (n i)) (Fin (p i)) ℤ)
      (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ),
      SP F (fun i ↦ .integerMatrix (Y i)) ∧ SP F (fun i ↦ .integerMatrix (Q i)) ∧
      ∀ i, IntegralBasis (Y i) (row (H i)) ∧ kernel (Q i) = row (H i) ∧
        EntriesAtMost (Y i) D ∧ EntriesAtMost (Q i) D := by
  let I := fun i ↦ Normal.cols (full i)
  let X := fun i ↦ (OddPivot.chart (H i) (I i))ᵀ
  have hv (i) : OddPivot.valid (H i) (I i) := (Normal.unit (full i)).ne_zero
  have v (i) : ((overQ (H i)ᵀ).submatrix (I i) id).det ≠ 0 := by
    change (((overQ (H i)).submatrix id (I i))ᵀ).det ≠ 0
    rw [det_transpose]
    exact hv i
  have he (i) : X i = overQ (H i)ᵀ * ((overQ (H i)ᵀ).submatrix (I i) id)⁻¹ := by
    unfold X OddPivot.chart
    rw [transpose_mul, transpose_nonsing_inv]
    rfl
  have basis (i) : IntegralBasis (H i)ᵀ (row (H i)) := ⟨full i, rfl⟩
  have chart (i) : Chart (row (H i)) (I i) (X i) := by
    rw [he]
    exact chartsAndSmallBases_aux_chart _ _ _ (basis i) (v i)
  have src : SP F (fun i ↦ .mat (overQ (H i))) := data
  have tr := src.transposed hn
  have keys : SP F (fun i ↦ OddPivot.indices (I i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have hX : SP F (fun i ↦ .mat (X i)) :=
    Run.transposed (A := fun i ↦ OddPivot.chart (H i) (I i))
      (OddPivot.chartCode keys hn data hv) hn
  have existsSmall (i) : ∃ t : ℤ, t ≠ 0 ∧ t.natAbs ≤ D ∧
      ∃ Y : Matrix (Fin (n i)) (Fin (p i)) ℤ, overQ Y = (t : ℚ) • X i ∧ EntriesAtMost Y D := by
    obtain ⟨Y, hy, hy'⟩ := chartsAndSmallBases_aux_small _ _ _ (basis i) (v i)
    refine ⟨_, (chartsAndSmallBases_aux_ratio _ _ (v i)).1, ?_, Y, by rw [he, hy],
      fun a b ↦ (hy' a b).trans (bound i)⟩
    rw [natAbs_π]
    exact ((integralBasis_iff _ _).mp (basis i)).atMost_iff.mp (μ_le_iff.mp (bound i)) _
  obtain ⟨t, Y, ht, hY, ok⟩ := chartsAndSmallBases_aux_scale D hX src.len existsSmall
  let Q := fun i ↦ (t i : ℤ) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) -
    Y i * (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ).submatrix (I i) id
  refine ⟨Y, Q, hY, ?_, ?_⟩
  · have one := hn.identityMatrix
    have left := one.matrixScale ht
    have right := Run.matrixMul (A := fun i ↦ overQ (Y i)) hY (one.pickRows (R := I) keys) hn
    have hq : SP F (fun i ↦ .mat ((t i : ℚ) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ) -
        overQ (Y i) * (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ).submatrix (I i) id)) := by
      refine hn.vec fun _ l a ↦ (hn.pull l).vector fun _ k b ↦ ?_
      exact ((((left.pull l).line a).pull k).entry b).subQ
        ((((right.pull l).line a).pull k).entry b)
    exact hq.congr fun i ↦ congrArg Value.mat (chartsAndSmallBases_aux_cast (I i) (Y i) (t i)).symm
  · intro i
    obtain ⟨a, b, c, d⟩ := ok i
    obtain ⟨h₁, h₂, h₃⟩ := chartsAndSmallBases_aux_eqns _ _ _ (chart i) _ _ a b c d
    exact ⟨h₁, h₂, d, h₃⟩

theorem chartsAndSmallBases_aux_compress {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
    (h : SP F (fun i ↦ .integerMatrix (H i))) :
    ∃ (k : Ω → ℕ) (A : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ),
      SP F (fun i ↦ .integerMatrix (A i)) ∧ ∀ i, LinearIndependent ℚ (overQ (A i)).row ∧
        row (A i) = row (H i) ∧ ∀ a b, ∃ j, A i a b = H i j b := by
  let R := fun i ↦ Elimination.selected (overQ (H i))
  have ha : SP F (fun i ↦ .mat (overQ (H i))) := h
  have keys := ha.greedyOrder (r := fun i ↦ Elimination.count (overQ (H i))) ha.len.empty
    fun _ ↦ (Elimination.count_eq _).symm
  exact ⟨_, fun i ↦ (H i).submatrix (R i) id, ha.pickRows (R := R) keys, fun i ↦
    ⟨Elimination.compressed_independent _, Elimination.compressed_span _,
      fun a _ ↦ ⟨R i a, rfl⟩⟩⟩

def chartsAndSmallBases_aux_good (D : ℕ) {m : ℕ}
    (L : RationalSpace (Fin m)) (out : Value) : Prop :=
  ∃ (k r : ℕ) (Φ : Matrix (Fin m) (Fin k) ℤ) (Q : Matrix (Fin r) (Fin m) ℤ),
    out = .pair (.integerMatrix Φ) (.integerMatrix Q) ∧
    IntegralBasis Φ L ∧ kernel Q = L ∧ EntriesAtMost Φ D ∧ EntriesAtMost Q D

end
end GroupOptimization.DeltaModularIP
end
