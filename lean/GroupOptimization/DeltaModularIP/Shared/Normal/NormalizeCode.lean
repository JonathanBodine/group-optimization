import Challenges.GroupConstrainedIP.Relaxation
import GroupOptimization.DeltaModularIP.Shared.Pricing.Uniform
import GroupOptimization.GroupConstrainedIP.Lemmas.BasisMinors
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassTable
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-!
# Bounded binary equations by a change of row basis

The cap concerns primitive full minors. Even when the displayed equations
have a large common content, a pivot and a scalar depending only on the cap
suffice. The change leaves the box, group data and objective untouched.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Normal

open Polyhedra Matrix IP Pricing

/-- Replace just the equations. Dimensions, pins, labels and costs are
definitionally the same on both sides. -/
abbrev replaceEquations (I : Center.Data) (T : Mat ℤ I.p I.n) (b : Vec ℤ I.p) :
    Center.Data :=
  { I with sys := { I.sys with T := T, b := b } }

end GroupOptimization.DeltaModularIP.Shared.Normal

end

/-!
# Exact division for a bounded pivot normalization

Use Paper II's greedy scan on the transpose. The denominator of each
entry in pivot coordinates divides the primitive pivot magnitude. Hence
multiplication by the factorial of the cap suffices for all columns.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Normal

open Polyhedra Matrix IP GroupConstrainedIP Pricing

variable {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)

include h in
theorem rank : (overQ H)ᵀ.rank = p := by
  rw [rank_eq_finrank_span_cols, col_transpose, finrank_span_eq_card h, Fintype.card_fin]

def cols : Fin p → Fin n := Greedy.order (overQ H)ᵀ ∅ (rank h)

def block : Mat ℤ p p := H.submatrix id (cols h)

theorem nonsingular : (block h).det ≠ 0 := by
  rw [← det_transpose, ← Int.cast_ne_zero (α := ℚ), IP.Lattice.Inverse.detCast,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ (rank h)).2

def matrix (D : ℕ) {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row) :
    Mat ℤ p n :=
  ((D.factorial : ℤ) • (IP.Lattice.numerator (block h) * H)).map
    (fun x ↦ x / ((block h).det.natAbs : ℤ))

def demand (D : ℕ) {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)
    (b : Vec ℤ p) : Vec ℤ p := fun i ↦
  ((D.factorial : ℤ) • (IP.Lattice.numerator (block h) *ᵥ b)) i / ((block h).det.natAbs : ℤ)

variable {D g a : ℕ} {I : Center.Data} (u : Eligible D g a I)

abbrev data : Center.Data :=
  replaceEquations I (matrix D u.full) (demand D u.full I.sys.b)

def Ready : Prop :=
  ∀ i, ((block u.full).det.natAbs : ℤ) * (data u).sys.b i =
      ((D.factorial : ℤ) • (IP.Lattice.numerator (block u.full) *ᵥ I.sys.b)) i ∧
    |(data u).sys.b i| ≤ ((I.n * (D.factorial * D) : ℕ) : ℤ)

end GroupOptimization.DeltaModularIP.Shared.Normal

end

/-! # Bounded equations for labelled binary optimization

The common content cancels between every replacement minor and the
selected minor. No computation of this content is required.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Normal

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

end GroupOptimization.DeltaModularIP.Shared.Normal

end

/-!
# Charged change of equations

Scan the transpose to obtain the pivot. The denominator of its inverse
remains a register through every division. Only row and column counts
and constants depending on the fixed cap are used as loop bounds.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Normal

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Pricing
open scoped Classical

variable {Ω : Type*} {E : Env Ω}

section Rows

variable {n p d : Ω → ℕ} {v w : ∀ i, Vec ℤ (p i)} {H : ∀ i, Mat ℤ (p i) (n i)}

private theorem scale (k : ℕ) (hv : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector ((k : ℤ) • v i)) := by
  refine hv.len.vector fun F l j ↦ ?_
  exact ((Run.const F k).castQ.mulQ ((hv.pull l).entry j)).congr fun _ ↦ by simp

private theorem divide (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (hv : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .integerVector (fun j ↦ v i j / (d i : ℤ))) := by
  have hb : SP E (fun i ↦ .heights fun _ : Fin (p i) ↦ (d i : ℤ)) := by
    refine hv.len.vector fun _ l _ ↦ ?_
    exact (hd.pull l).congr fun _ ↦ by simp
  have pair := hv.divArrayPass hb hs fun i _ ↦ by exact_mod_cast pos i
  exact pair.share hs fun _ l h ↦ h.fst.integer (l.silent hs)

private theorem transform (k : ℕ) (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (h : SP E (fun i ↦ .integerMatrix (H i))) :
    ISP E (fun i ↦ .integerMatrix (((k : ℤ) • H i).map (fun x ↦ x / (d i : ℤ)))) := by
  refine (h.len.integer hs).vec fun _ l hj ↦ ?_
  have row := (h.pull l).get (i := fun j ↦ j.2) hj
  exact divide (l.silent hs) (hd.pull l) (fun j ↦ pos j.1) (scale k row)

private theorem test (k : ℕ) (hd : SP E (fun i ↦ .rat (d i)))
    (hn : SP E (fun i ↦ .idx (n i)))
    (hv : SP E (fun i ↦ .integerVector (v i)))
    (hw : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .bit (decide (∀ j, (d i : ℤ) * w i j = v i j ∧
      |w i j| ≤ ((n i * k : ℕ) : ℤ)))) := by
  have cap := (hn.mul (Run.const E k)).castQ
  refine hv.len.all (R := fun i j ↦ (d i : ℤ) * w i j = v i j ∧
    |w i j| ≤ ((n i * k : ℕ) : ℤ)) fun _ l hj ↦ ?_
  have t := (hw.pull l).entry hj
  have eq := ((hd.pull l).mulQ t).eqQ ((hv.pull l).entry hj)
  exact (eq.conj (t.absQ.leQ (cap.pull l))).iff fun _ ↦ by norm_cast

private theorem pivotCode (h : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (ht : SP E (fun i ↦ .mat (overQ (H i)))) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .inverseZ (IP.Lattice.Inverse.ofDet (nonsingular (h i)))) := by
  have tr := ht.transposed hn
  have r := tr.greedyOrder tr.len.empty (fun i ↦ rank (h i))
  have b : SP E (fun i ↦ .mat (overQ (block (h i)))) := ht.pickColumns r
  exact b.integerInverse _

end Rows

variable {D g a : ℕ} {J : Ω → Center.Data}

/-- Compute both arrays and compare the scaled demand against its
reconstruction, even when the demand has no integral preimage. -/
theorem prepareCode (hs : ∀ i, E.oracle i = silent)
    (arg : SP E (fun i ↦ (J i).input)) (u : ∀ i, Eligible D g a (J i)) :
    ISP E (fun i ↦ .pair (.bit (decide (Ready (u i)))) (data (u i)).input) := by
  have hn := arg.snd.snd.snd.snd.snd.fst.len
  have ht : SP E (fun i ↦ .mat (overQ (J i).sys.T)) := arg.snd.fst
  have inv := pivotCode (fun i ↦ (u i).full) ht hn
  have pos := fun i ↦ (IP.Lattice.Inverse.ofDet (nonsingular (u i).full)).pos
  have product : SP E (fun i ↦ .integerMatrix
      (IP.Lattice.numerator (block (u i).full) * (J i).sys.T)) := by
    refine (inv.snd.matrixMul ht hn).congr fun i ↦ ?_
    rw [overQ, overQ, ← Matrix.map_mul]
    rfl
  have mat := transform D.factorial hs inv.fst pos product
  have num := scale D.factorial (inv.snd.matrixVecZ arg.snd.snd.fst)
  have rhs := divide hs inv.fst pos num
  refine rhs.share hs fun _ l b ↦ ?_
  have silent' := l.silent hs
  have ok := test (D.factorial * D) (inv.fst.pull l) (hn.pull l) (num.pull l) b
  have ready := ok.iff (B := fun i ↦ Ready (u i)) fun _ ↦ Iff.rfl
  exact (ready.integer silent').pair (((arg.fst.pull l).integer silent').pair
    ((mat.pull l silent').pair ((b.both (arg.snd.snd.snd.pull l)).integer silent')))

private theorem empty {I : Center.Data} (u : Eligible D g a I) (hn : I.n = 0) :
    Ready u ∧ (data u).input = I.input := by
  have row (i : Fin I.p) : False := by
    have := (cols u.full i).isLt
    omega
  have mat : matrix D u.full = I.sys.T := Matrix.ext fun i _ ↦ (row i).elim
  have rhs : demand D u.full I.sys.b = I.sys.b := funext fun i ↦ (row i).elim
  exact ⟨fun i ↦ (row i).elim, by simp only [Center.Data.input, data, replaceEquations, mat, rhs]⟩

/-- The original cost denominators supply the arithmetic seed for every
nonempty input. With no variables, independence forces the rows to be
empty as well, so the original arrays already encode the normalized data. -/
theorem prepareAct (arg : Act E (fun i ↦ (J i).input)) (u : ∀ i, Eligible D g a (J i)) :
    Act E (fun i ↦ .pair (.bit (decide (Ready (u i)))) (data (u i)).input) := by
  have cost := arg.snd.snd.snd.snd.snd
  refine cost.fst.len.byZero ?_ ?_
  · have orig := (cost.fst.len.bool true).pair arg
    refine actCongr (actOn orig (fun i ↦ (J i).n = 0)) fun i ↦ ?_
    obtain ⟨yes, he⟩ := empty (u i.val) i.property
    rw [he, decide_eq_true yes]
  have seed := seedOfFractions (actOn cost (fun i ↦ (J i).n ≠ 0))
    (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact computeAct seed (actOn arg (fun i ↦ (J i).n ≠ 0)) fun _ hs input ↦
    prepareCode (J := fun i : {i // (J i).n ≠ 0} ↦ J i.val) hs input (fun i ↦ u i.val)

end GroupOptimization.DeltaModularIP.Shared.Normal

end
