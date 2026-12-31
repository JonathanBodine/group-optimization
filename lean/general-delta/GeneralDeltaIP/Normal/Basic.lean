import GeneralDeltaIP.Normal.Pivot

/-! # Bounded equations for labelled binary optimization

The common content cancels between every replacement minor and the
selected minor. No computation of this content is required.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Normal

open Polyhedra Matrix IP GroupConstrainedIP Pricing

variable {p n D g a : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)
  (c : Cap.AtMost (Cap.rowSpace H) D)

theorem entry (i : Fin p) (j : Fin n) :
    ((IP.Lattice.numerator (block h) * H) i j).natAbs =
      Cap.magnitude H (Function.update (cols h) i j) := by
  have tr : (IP.Lattice.numerator (block h) * H)ᵀ = Affine.numerator Hᵀ (cols h) := by
    unfold Affine.numerator IP.Lattice.numerator block
    dsimp only
    rw [transpose_mul, transpose_smul, adjugate_transpose, ← transpose_submatrix, det_transpose]
  change ((IP.Lattice.numerator (block h) * H)ᵀ j i).natAbs = _
  rw [tr, Affine.entry_minor, ← transpose_submatrix, ← transpose_submatrix, det_transpose,
    det_transpose, Int.natAbs_mul, ← block, Int.natAbs_sign_of_ne_zero (nonsingular h), one_mul]
  rfl

include c in
theorem exact_division :
    ((block h).det.natAbs : ℤ) • matrix D h =
      (D.factorial : ℤ) • (IP.Lattice.numerator (block h) * H) := by
  have pres : Cap.Presents H (Cap.rowSpace H) := ⟨h,rfl⟩
  have nz := (Cap.normalized_ne_zero_iff H (cols h)).mpr
    (Int.natAbs_ne_zero.mpr (nonsingular h))
  have dvd := Nat.dvd_factorial (Nat.pos_of_ne_zero nz) (pres.atMost_iff.mp c (cols h))
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  apply Int.mul_ediv_cancel'
  rw [Int.natCast_dvd, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    entry]
  change Cap.magnitude H (cols h) ∣ _
  rw [← Cap.content_mul_normalized, mul_comm]
  exact Nat.mul_dvd_mul dvd (Cap.content_dvd H _)

include c in
theorem matrix_bound (i : Fin p) (j : Fin n) :
    |matrix D h i j| ≤ ((D.factorial * D : ℕ) : ℤ) := by
  have pres : Cap.Presents H (Cap.rowSpace H) := ⟨h,rfl⟩
  have he := congrArg Int.natAbs (congrFun (congrFun (exact_division h c) i) j)
  simp only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, entry] at he
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (nonsingular h)))
  rw [he, ← Cap.content_mul_normalized, mul_left_comm (block h).det.natAbs D.factorial]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (nonsingular h)))
      (Cap.content_dvd H (cols h))) (pres.atMost_iff.mp c _))

theorem nonzero : ((block h).det.natAbs : ℚ) ≠ 0 := by
  exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h)

theorem numerator_cast :
    overQ (IP.Lattice.numerator (block h)) =
      ((block h).det.natAbs : ℚ) • (overQ (block h))⁻¹ :=
  (IP.Lattice.Inverse.ofDet (nonsingular h)).num_cast

include c in
theorem matrix_cast :
    overQ (matrix D h) = (D.factorial : ℚ) • ((overQ (block h))⁻¹ * overQ H) := by
  apply smul_right_injective _ (nonzero h)
  dsimp only
  rw [smul_comm ((block h).det.natAbs : ℚ), ← Matrix.smul_mul, ← numerator_cast,
    overQ, overQ, overQ, ← Matrix.map_mul]
  ext i j
  have he := congrFun (congrFun (exact_division h c) i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom] at he ⊢
  simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) he

theorem unit : IsUnit (overQ (block h)).det :=
  isUnit_iff_ne_zero.mpr (IP.Lattice.Inverse.ofDet (nonsingular h)).rational_ne

private theorem row_le {A B : Mat ℤ p n} {M : Mat ℚ p p}
    (he : overQ A = M * overQ B) : Cap.rowSpace A ≤ Cap.rowSpace B := by
  rw [Cap.rowSpace_eq_range, Cap.rowSpace_eq_range]
  rintro _ ⟨x,rfl⟩
  refine ⟨Mᵀ *ᵥ x, ?_⟩
  change (overQ B)ᵀ *ᵥ Mᵀ *ᵥ x = (overQ A)ᵀ *ᵥ x
  rw [he, transpose_mul, mulVec_mulVec]

theorem factorial_ne (D : ℕ) : (D.factorial : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos D).ne'

include c in
theorem presentation : Cap.Presents (matrix D h) (Cap.rowSpace H) := by
  have he := matrix_cast h c
  have hs : Cap.rowSpace (matrix D h) = Cap.rowSpace H := by
    refine le_antisymm (row_le ((he.trans (Matrix.smul_mul _ _ _).symm))) ?_
    apply row_le (M := (D.factorial : ℚ)⁻¹ • overQ (block h))
    rw [he, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ (unit h),
      Matrix.one_mul, inv_smul_smul₀ (factorial_ne D)]
  refine ⟨?_,hs⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  change p = Module.finrank ℚ (Cap.rowSpace (matrix D h))
  rw [hs]
  exact (Cap.Presents.dim (A := H) ⟨h,rfl⟩).symm

/-- The exact target, before the integrality and range tests. -/
def target (D : ℕ) {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)
    (b : Vec ℤ p) : Vec ℚ p := (D.factorial : ℚ) • ((overQ (block h))⁻¹ *ᵥ intVec ℚ b)

theorem target_iff (b y : Vec ℤ p) :
    intVec ℚ y = target D h b ↔
      ∀ i, ((block h).det.natAbs : ℤ) * y i =
        ((D.factorial : ℤ) • (IP.Lattice.numerator (block h) *ᵥ b)) i := by
  rw [← (smul_right_injective (Vec ℚ p) (nonzero h)).eq_iff, target]
  rw [smul_comm ((block h).det.natAbs : ℚ), ← Matrix.smul_mulVec, ← numerator_cast,
    funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hc : ((IP.Lattice.numerator (block h) *ᵥ b) i : ℚ) =
      (overQ (IP.Lattice.numerator (block h)) *ᵥ intVec ℚ b) i :=
    (Int.castRingHom ℚ).map_mulVec _ _ _
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hc.symm, ← Int.cast_inj (α := ℚ)]
  simp only [intVec, smul_eq_mul, Int.cast_mul, Int.cast_natCast]

theorem demand_unique {b y : Vec ℤ p} (he : intVec ℚ y = target D h b) :
    demand D h b = y := by
  funext i
  apply Int.ediv_eq_of_eq_mul_left (by exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h))
  rw [← (target_iff h b y).mp he i, mul_comm]

include c in
theorem image (x : Vec ℤ n) :
    intVec ℚ (matrix D h *ᵥ x) = target D h (H *ᵥ x) := by
  have cast (A : Mat ℤ p n) : intVec ℚ (A *ᵥ x) = overQ A *ᵥ intVec ℚ x :=
    funext ((Int.castRingHom ℚ).map_mulVec A x)
  rw [cast, matrix_cast h c, smul_mulVec, ← mulVec_mulVec, target, cast]

include c in
theorem equations {b y : Vec ℤ p} (he : intVec ℚ y = target D h b) (x : Vec ℤ n) :
    matrix D h *ᵥ x = y ↔ H *ᵥ x = b := by
  have inj : Function.Injective (intVec (n := p) ℚ) :=
    fun _ _ hf ↦ funext fun i ↦ Int.cast_injective (congrFun hf i)
  have inv := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (unit h)))
  rw [← inj.eq_iff, image h c, he, target, target]
  exact (smul_right_injective _ (factorial_ne D)).eq_iff.trans (inv.eq_iff.trans inj.eq_iff)

include c in
theorem image_bound {x : Vec ℤ n} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (i : Fin p) :
    |(matrix D h *ᵥ x) i| ≤ ((n * (D.factorial * D) : ℕ) : ℤ) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |matrix D h i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ((D.factorial * D : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hx j).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx j).2).trans (matrix_bound h c i j)
    _ = _ := by simp

variable {I : Center.Data} (u : Eligible D g a I)

theorem bound (i : Fin I.p) (j : Fin I.n) :
    |(data u).sys.T i j| ≤ ((D.factorial * D : ℕ) : ℤ) :=
  matrix_bound u.full u.cap i j

theorem eligible_with (b : Vec ℤ I.p) :
    Eligible D g a (replaceEquations I (matrix D u.full) b) := by
  have pres := presentation u.full u.cap
  refine ⟨pres.1, ?_, ?_, u.order, u.pins, u.integral⟩
  · change Cap.AtMost (Cap.rowSpace (matrix D u.full)) D
    rw [pres.2]
    exact u.cap
  · change d₂ (Cap.rowSpace (matrix D u.full)) ≤ a
    rw [pres.2]
    exact u.near

theorem eligible : Eligible D g a (data u) := eligible_with u _

theorem ready_iff :
    Ready u ↔ ∃ b : Vec ℤ I.p, intVec ℚ b = target D u.full I.sys.b ∧
      ∀ i, |b i| ≤ ((I.n * (D.factorial * D) : ℕ) : ℤ) := by
  constructor
  · intro r
    exact ⟨(data u).sys.b, (target_iff u.full _ _).mpr fun i ↦ (r i).1, fun i ↦ (r i).2⟩
  rintro ⟨b,hb,hs⟩ i
  have he : (data u).sys.b = b := demand_unique u.full hb
  rw [he]
  exact ⟨(target_iff u.full _ _).mp hb i, hs i⟩

theorem infeasible (r : ¬ Ready u) : I.problem.Correct .infeasible := by
  intro x hx
  apply r
  refine (ready_iff u).mpr ⟨matrix D u.full *ᵥ x, ?_,
    image_bound u.full u.cap (u.pins.interval hx)⟩
  have he : I.sys.T *ᵥ x = I.sys.b := hx.1.1
  rw [image u.full u.cap, he]

theorem feasible_with {b : Vec ℤ I.p} (hb : intVec ℚ b = target D u.full I.sys.b)
    (x : Vec ℤ I.n) :
    (replaceEquations I (matrix D u.full) b).problem.Feasible x ↔ I.problem.Feasible x :=
  and_congr (and_congr (equations u.full u.cap hb x) Iff.rfl) Iff.rfl

theorem correct_with {b : Vec ℤ I.p} (hb : intVec ℚ b = target D u.full I.sys.b)
    (z : Answer I.n) :
    (replaceEquations I (matrix D u.full) b).problem.Correct z ↔ I.problem.Correct z := by
  have f := feasible_with u hb
  cases z with
  | infeasible => exact forall_congr' fun x ↦ not_congr (f x)
  | optimal x =>
    exact and_congr (f x) (forall_congr' fun y ↦ imp_congr (f y) Iff.rfl)
  | unbounded x d =>
    exact iff_of_false ((eligible_with u b).pins.not_unbounded x d) (u.pins.not_unbounded x d)

theorem correct (r : Ready u) (z : Answer I.n) :
    (data u).problem.Correct z ↔ I.problem.Correct z :=
  correct_with u ((target_iff u.full _ _).mpr fun i ↦ (r i).1) z

theorem reduction : Reduction := by
  intro D g a I h
  refine ⟨cols h.full, matrix D h.full, nonsingular h.full, matrix_cast h.full h.cap,
    bound h, (presentation h.full h.cap).2, eligible_with h, fun b hb ↦
      ⟨equations h.full h.cap hb, correct_with h hb⟩, ?_⟩
  exact fun hn ↦ infeasible h (mt (ready_iff h).mp hn)

end GroupOptimization.GeneralDeltaIP.Normal
