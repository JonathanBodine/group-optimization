import GroupOptimization.DeltaModularIP.Shared.Lattice.Box
import GroupOptimization.DeltaModularIP.Shared.Window.Working
import GroupOptimization.GroupConstrainedIP.Lemmas.BasisMinors
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import TrimodularIP.Reduction.Lineality

/-!
# A small equation basis from a row pivot

The selector reads coordinates of a row-value vector. Its product with
the constraint matrix is nonsingular. Unlike the saturated construction,
this interface allows a pivot determinant larger than the content.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot

open Polyhedra Matrix GroupSFM.Machine GroupConstrainedIP

structure Data (I : Instance) where
  B : Mat ℤ I.n I.n
  P : Mat ℤ I.n I.m
  H : Mat ℤ (I.m - I.n) I.m

variable {I : Instance}

structure Data.Valid (F : Data I) (Δ : ℕ) : Prop where
  product : F.B = F.P * I.A
  nonsingular : F.B.det ≠ 0
  det_le : F.B.det.natAbs ≤ Δ
  presentation : Cap.Presents F.H I.kernel
  bound : ∀ i j, (F.H i j).natAbs ≤ 2 * Δ
  selected : ∃ r : Fin I.n → Fin I.m, Function.Injective r ∧
    F.P = (1 : Mat ℤ I.m I.m).submatrix r id

def Data.input (F : Data I) : Value :=
  .pair (.integerMatrix F.B) (.pair (.integerMatrix F.P) (.integerMatrix F.H))

end GroupOptimization.DeltaModularIP.Shared.Pivot

end

/-!
# Pivot rows and the scaled residual matrix

Use Paper II's greedy order and signed adjugate as in its proof of strict
modularity. In the general case the new coordinates need not be integral.
Multiplying by the absolute determinant clears every denominator.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} (h : I.Promised Δ)

def rows : Fin I.n → Fin I.m := Greedy.order (overQ I.A) ∅ h.1

def block : Mat ℤ I.n I.n := I.A.submatrix (rows h) id

def selector : Mat ℤ I.n I.m := (1 : Mat ℤ I.m I.m).submatrix (rows h) id

theorem rows_injective : Function.Injective (rows h) :=
  (Greedy.order_spec _ _ h.1).2.injective.of_comp

theorem block_eq : block h = selector h * I.A := by
  unfold selector
  have he := Matrix.submatrix_mul (1 : Mat ℤ I.m I.m) I.A (rows h) id id Function.bijective_id
  rw [Matrix.one_mul, submatrix_id_id] at he
  exact he

theorem nonsingular : (block h).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ), IP.Lattice.Inverse.detCast, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ h.1).2

theorem det_le : (block h).det.natAbs ≤ Δ := h.2 (rows h)

/-- The scaled defect of projecting onto the columns of the constraint
matrix using only the selected coordinates. -/
def K : Mat ℤ I.m I.m :=
  ((block h).det.natAbs : ℤ) • 1 - (I.A * IP.Lattice.numerator (block h)) * selector h

theorem annihilates : K h * I.A = 0 := by
  rw [K, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← block_eq, Matrix.mul_assoc, IP.Lattice.numerator_mul, Matrix.mul_smul,
    Matrix.mul_one, sub_self]

theorem scaled_bound (i : Fin I.m) (j : Fin I.n) :
    ((I.A * IP.Lattice.numerator (block h)) i j).natAbs ≤ Δ := by
  change (Affine.numerator I.A (rows h) i j).natAbs ≤ Δ
  rw [Affine.entry_minor, Int.natAbs_mul, ← block, Int.natAbs_sign_of_ne_zero (nonsingular h),
    one_mul]
  exact h.2 _

/-- Multiplication by the selector on the right pads missing columns with
zeros. Injectivity ensures no selected columns are added together. -/
theorem padded_bound (i j : Fin I.m) :
    (((I.A * IP.Lattice.numerator (block h)) * selector h) i j).natAbs ≤ Δ := by
  rw [Matrix.mul_apply]
  by_cases he : ∃ k, rows h k = j
  · obtain ⟨k,rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · have hsel : selector h k (rows h k) = 1 := Matrix.one_apply_eq _
      rw [hsel, mul_one]
      exact scaled_bound h i k
    intro l _ hl
    simp [selector, (rows_injective h).ne hl]
  push Not at he
  simp [selector, he]

theorem K_bound (i j : Fin I.m) : (K h i j).natAbs ≤ 2 * Δ := by
  have hd : ((((block h).det.natAbs : ℤ) • (1 : Mat ℤ I.m I.m)) i j).natAbs ≤ Δ := by
    by_cases he : i = j
    · subst j
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.natAbs_natCast]
      exact det_le h
    simp [he]
  rw [K, Matrix.sub_apply, two_mul]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hd (padded_bound h i j))

end GroupOptimization.DeltaModularIP.Shared.Pivot

end

/-!
# Selecting a basis of row dependencies

The transpose of the residual matrix maps into the kernel and acts
there by a nonzero scalar. A second greedy scan extracts independent
rows from this spanning system, preserving the entry bound.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} (h : I.Promised Δ)

theorem cast_K :
    overQ (K h) = ((block h).det.natAbs : ℚ) • (1 : Mat ℚ I.m I.m) -
      overQ I.A * overQ (IP.Lattice.numerator (block h)) * overQ (selector h) := by
  rw [K, overQ, overQ, overQ, overQ, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Matrix.one_apply]
  split <;> simp

theorem residual_action {y : Vec ℚ I.m} (hy : y ∈ I.kernel) :
    (overQ (K h))ᵀ *ᵥ y = ((block h).det.natAbs : ℚ) • y := by
  change (overQ I.A)ᵀ *ᵥ y = 0 at hy
  rw [cast_K, transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_mul,
    sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hy, mulVec_zero,
    mulVec_zero, sub_zero]

theorem rowSpace_K : Cap.rowSpace (K h) = I.kernel := by
  rw [Cap.rowSpace_eq_range]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (overQ I.A)ᵀ *ᵥ ((overQ (K h))ᵀ *ᵥ x) = 0
    rw [mulVec_mulVec, ← transpose_mul, overQ, overQ, ← Matrix.map_mul, annihilates]
    simp
  intro y hy
  have hd : ((block h).det.natAbs : ℚ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h)
  refine ⟨((block h).det.natAbs : ℚ)⁻¹ • y, ?_⟩
  change (overQ (K h))ᵀ *ᵥ (((block h).det.natAbs : ℚ)⁻¹ • y) = y
  rw [mulVec_smul, residual_action h hy, inv_smul_smul₀ hd]

theorem rank_K : (overQ (K h)).rank = I.m - I.n := by
  rw [← rank_transpose, rank_eq_finrank_span_cols, col_transpose]
  change Module.finrank ℚ (Cap.rowSpace (K h)) = _
  rw [rowSpace_K]
  exact Lattice.finrank_equations h.1

def equations : Mat ℤ (I.m - I.n) I.m :=
  (K h).submatrix (Greedy.order (overQ (K h)) ∅ (rank_K h)) id

theorem presentation : Cap.Presents (equations h) I.kernel := by
  have hi : LinearIndependent ℚ (overQ (equations h)).row :=
    (Greedy.order_spec _ _ (rank_K h)).2
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [← rowSpace_K h]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ (K h)) ∅ (rank_K h) i, rfl⟩
  have he : Module.finrank ℚ I.kernel = I.m - I.n := Lattice.finrank_equations h.1
  change _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ (equations h)).row))
  rw [he, finrank_span_eq_card hi, Fintype.card_fin]

def data : Data I := ⟨block h, selector h, equations h⟩

theorem valid : (data h).Valid Δ :=
  ⟨block_eq h, nonsingular h, det_le h, presentation h, fun _ _ ↦ K_bound h _ _,
    rows h, rows_injective h, rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Pivot

end

/-!
# Reading a row window through a nonsingular pivot

The square quotient is taken at the pivot itself. Its order can be
larger than the content, but is bounded by the minor promise. The machine
needs only a numbered table for this square matrix and the selector.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix GroupSFM GroupOptimization.DeltaModularIP.Shared.Lattice TrimodularIP.Short

variable {I : Instance} {Δ : ℕ} (F : Data I)

/-- Read each column of the selector and translate the target by the lower corner. -/
def shifted (R : Labelling.{0} I.n) (ℓ : Fin I.m → ℤ) : Labelling.{0} I.m :=
  ⟨R.m, R.G, R.add, R.e, fun i ↦ IP.evaluate R.γ (F.P.col i),
    IP.evaluate R.γ (-(F.P *ᵥ ℓ))⟩

def decode (z : Fin I.m → ℤ) : Fin I.n → ℤ :=
  IP.Lattice.decode F.B (F.P *ᵥ z)

/-- Integer coefficients scaled by the absolute pivot determinant. -/
def cost (f : Fin I.n → ℤ) : Fin I.m → ℤ :=
  f ᵥ* (IP.Lattice.numerator F.B * F.P)

variable (R : Labelling.{0} I.n) (Q : Window.Query I Δ)

/-- The minimization problem on increments from the lower corner. -/
def box : Center.Data where
  p := I.m - I.n
  n := I.m
  L := F.shifted R Q.lower
  sys := ⟨F.H, -(F.H *ᵥ Q.lower), fun _ ↦ some 0, fun i ↦ some (Q.upper i - Q.lower i)⟩
  c := integers (-(F.cost Q.f))

def binary : Center.Data :=
  Bits.replicate (F.box R Q) (width Q.lower Q.upper)

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Lifting through the pivot

The equations first put the word in the rational column space of the
original matrix. On that space the selected entries determine the whole
word. The numbered table certifies integrality of their inverse image.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix GroupSFM Polyhedra GroupConstrainedIP GroupOptimization.DeltaModularIP.Shared.Lattice

variable {I : Instance} {Δ : ℕ} (F : Data I) {R : Labelling.{0} I.n}

theorem decode_mulVec (hF : F.Valid Δ) (v : Fin I.n → ℤ) :
    F.decode (I.A *ᵥ v) = v := by
  rw [decode, mulVec_mulVec, ← hF.product, IP.Lattice.decode_mul F.B hF.nonsingular]

theorem lift (hF : F.Valid Δ) {z : Fin I.m → ℤ} {v : Fin I.n → ℤ}
    (hz : F.H *ᵥ z = 0) (hv : F.B *ᵥ v = F.P *ᵥ z) : I.A *ᵥ v = z := by
  obtain ⟨x, hx⟩ := (equations_iff (C := I.A) hF.presentation z).mp hz
  change overQ I.A *ᵥ x = intVec ℚ z at hx
  have hp : overQ F.B = overQ F.P * overQ I.A := by
    rw [hF.product, overQ, overQ, overQ, ← Matrix.map_mul]
  have hd : (overQ F.B).det ≠ 0 := by
    rw [← IP.Lattice.Inverse.detCast]
    exact_mod_cast hF.nonsingular
  have he : intVec ℚ v = x := by
    apply mulVec_injective_of_det_ne_zero hd
    rw [CircuitRows.product, hv, ← CircuitRows.product, hp, ← mulVec_mulVec, hx]
  have hu : intVec ℚ (I.A *ᵥ v) = intVec ℚ z := by
    rw [← CircuitRows.product, he, hx]
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun hu i)

theorem unique_lift_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (z : Fin I.m → ℤ) :
    (∃! v : Fin I.n → ℤ, I.A *ᵥ v = z) ↔
      F.H *ᵥ z = 0 ∧ IP.evaluate R.γ (F.P *ᵥ z) = 0 := by
  rw [hR.2.2.2]
  constructor
  · rintro ⟨v, rfl, _⟩
    exact ⟨equations_mulVec (C := I.A) hF.presentation v, v, by rw [mulVec_mulVec, hF.product]⟩
  · rintro ⟨hz, v, hv⟩
    refine ⟨v, F.lift hF hz hv, fun w hw ↦ ?_⟩
    rw [← F.decode_mulVec hF w, hw, ← F.lift hF hz hv, F.decode_mulVec hF]

theorem evaluate_shifted (R : Labelling.{0} I.n) (ℓ x : Fin I.m → ℤ) :
    IP.evaluate (F.shifted R ℓ).γ x = IP.evaluate R.γ (F.P *ᵥ x) := by
  let φ := (IP.labelHom R.γ).comp F.P.mulVecLin.toAddMonoidHom
  have he : (F.shifted R ℓ).γ = IP.coordinates φ := by
    funext i
    simp [φ, shifted, IP.coordinates]
    rfl
  rw [he]
  exact IP.evaluate_coordinates φ x

theorem shifted_lift_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (ℓ x : Fin I.m → ℤ) :
    (∃! v : Fin I.n → ℤ, I.A *ᵥ v = ℓ + x) ↔
      F.H *ᵥ x = -(F.H *ᵥ ℓ) ∧ IP.evaluate (F.shifted R ℓ).γ x = (F.shifted R ℓ).r := by
  rw [F.unique_lift_iff hF hR, F.evaluate_shifted, add_comm ℓ, mulVec_add, mulVec_add,
    eq_neg_iff_add_eq_zero]
  change _ ∧ IP.labelHom R.γ _ = 0 ↔ _ ∧ IP.labelHom R.γ _ = IP.labelHom R.γ (-(F.P *ᵥ ℓ))
  rw [map_add, map_neg, eq_neg_iff_add_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Maximization in the row window

Increments preserve the original objective up to translation, reversal
and multiplication by the positive absolute pivot determinant.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix GroupSFM GroupOptimization.DeltaModularIP.Shared.Lattice TrimodularIP.Short

variable {I : Instance} {Δ : ℕ} (F : Data I) (R : Labelling.{0} I.n) (Q : Window.Query I Δ)

theorem window (hQ : Q.Valid) : Bits.Window (F.box R Q) (width Q.lower Q.upper) :=
  ⟨fun _ ↦ rfl, fun i ↦ congrArg some (width_eq hQ.ordered i).symm⟩

theorem cost_shift (hF : F.Valid Δ) {x : Fin I.m → ℤ} {v : Fin I.n → ℤ}
    (hv : I.A *ᵥ v = Q.lower + x) :
    F.cost Q.f ⬝ᵥ Q.lower + F.cost Q.f ⬝ᵥ x = (F.B.det.natAbs : ℤ) * (Q.f ⬝ᵥ v) := by
  rw [← dotProduct_add, ← hv, cost, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    ← hF.product, IP.Lattice.numerator_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

theorem box_cost (x : Fin I.m → ℤ) :
    IP.evaluate (F.box R Q).problem.c x = -((F.cost Q.f ⬝ᵥ x : ℤ) : ℚ) := by
  change IP.evaluate (integers (-(F.cost Q.f))).val x = _
  rw [neg_val, eval_neg]

variable {R Q}

theorem box_feasible_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    (x : Fin I.m → ℤ) :
    (F.box R Q).problem.Feasible x ↔
      (Q.lower ≤ Q.lower + x ∧ Q.lower + x ≤ Q.upper) ∧
      ∃! v : Fin I.n → ℤ, I.A *ᵥ v = Q.lower + x := by
  have hw : IP.Within (F.box R Q).sys.lower (F.box R Q).sys.upper x ↔
      ∀ i : Fin I.m, 0 ≤ x i ∧ x i ≤ (width Q.lower Q.upper i : ℤ) :=
    Bits.window_iff (F.window R Q hQ) x
  simp only [width_eq hQ.ordered, le_sub_iff_add_le, add_comm (x _)] at hw
  rw [F.shifted_lift_iff hF hR, le_add_iff_nonneg_right]
  constructor
  · rintro ⟨⟨he, hb⟩, hg⟩
    exact ⟨⟨fun i ↦ (hw.mp hb i).1, fun i ↦ (hw.mp hb i).2⟩, he, hg⟩
  · rintro ⟨⟨hl, hu⟩, he, hg⟩
    exact ⟨⟨he, hw.mpr (fun i ↦ ⟨hl i, hu i⟩)⟩, hg⟩

theorem box_encode (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    {v : Fin I.n → ℤ} (hv : Q.lower ≤ I.A *ᵥ v ∧ I.A *ᵥ v ≤ Q.upper) :
    (F.box R Q).problem.Feasible (I.A *ᵥ v - Q.lower) := by
  rw [F.box_feasible_iff hF hR hQ, add_sub_cancel]
  refine ⟨hv, v, rfl, fun w hw ↦ ?_⟩
  exact (F.decode_mulVec hF w).symm.trans ((congrArg F.decode hw).trans (F.decode_mulVec hF v))

theorem box_optimal (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid)
    {x : Fin I.m → ℤ} (hx : (F.box R Q).problem.Correct (.optimal x)) :
    Q.Best (some (F.decode (Q.lower + x))) := by
  obtain ⟨hb, v, hv, _⟩ := (F.box_feasible_iff hF hR hQ x).mp hx.1
  rw [← hv, F.decode_mulVec hF, Window.Query.Best]
  refine ⟨by rw [hv]; exact hb, fun w hw ↦ ?_⟩
  have hc := hx.2 _ (F.box_encode hF hR hQ hw)
  have hp : 0 < (F.B.det.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hF.nonsingular
  rw [F.box_cost, F.box_cost, neg_le_neg_iff, Int.cast_le,
    ← add_le_add_iff_left (F.cost Q.f ⬝ᵥ Q.lower), F.cost_shift Q hF (add_sub_cancel _ _).symm,
    F.cost_shift Q hF hv, mul_le_mul_iff_right₀ hp] at hc
  exact hc

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Constructing the quotient at a pivot

The only size supplied to the quotient program in addition to the input
dimension and singleton group order is the fixed index bound `Δ`.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

/-- Computing a table supplies usable labels on the pivot coordinates. -/
theorem tableAct (u : Act E (fun _ ↦ Seed.seed true))
    (hn : Act E (fun i ↦ .idx (I i).n))
    (data : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ) :
    ∃ R : ∀ i, Labelling.{0} (I i).n, Act E (fun i ↦ (R i).input) ∧
      ∀ i, Shared.Lattice.IsTable (F i).B (R i) := by
  obtain ⟨q, d, e, run⟩ := Shared.Lattice.tableProgram
  have t := TrimodularIP.Lineality.labels u hn
  have cap : Act E (fun _ ↦ .idx Δ) := mapAct u hn fun D _ ↦ Run.const D Δ
  have sz := ((indexBound hn).add (.const 1)).add (.const Δ)
  obtain ⟨out, hout, ok⟩ := subroutine ((t.pair data.fst).pair cap) sz fun i ↦
    run Δ (I i).n (TrimodularIP.Short.trivialLabels (I i).n) (F i).B
      (h i).nonsingular (h i).det_le
  choose R hR using ok
  exact ⟨R, (actCongr hout fun i ↦ (hR i).1).snd, fun i ↦ (hR i).2⟩

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Shifting a pivot table and the objective

The column evaluation adapts the labelling program of Paper II in
`GroupConstrainedIP/RankOrderMinorsRestriction.lean`. The target must
also account for the (possibly very large) lower endpoint.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem shiftedCode (hs : ∀ i, E.oracle i = silent)
    (t : SP E (fun i ↦ (R i).input)) (p : SP E (fun i ↦ .integerMatrix (F i).P))
    {ℓ : ∀ i, Vec ℤ (I i).m} (l : SP E (fun i ↦ .integerVector (ℓ i))) :
    ISP E (fun i ↦ ((F i).shifted (R i) (ℓ i)).input) := by
  have g : ISP E (fun i ↦ .labels (R i).e ((F i).shifted (R i) (ℓ i)).γ) := by
    refine (l.len.integer hs).vec fun D k hj ↦ ?_
    have c : SP D (fun i ↦ .heights ((F i.1).P.col i.2)) := (p.pull k).matrixColumn hj
    exact (t.pull k).evaluateZ c (k.silent hs)
  exact (t.fst.integer hs).pair (g.pair (t.evaluateZ (negProgram (p.matrixVecZ l)) hs))

/-- Scale by the absolute determinant and negate for minimization. -/
theorem costCode (h : ∀ i, (F i).Valid Δ)
    (b : SP E (fun i ↦ .integerMatrix (F i).B))
    (p : SP E (fun i ↦ .integerMatrix (F i).P))
    (m : SP E (fun i ↦ .idx (I i).m))
    {f : ∀ i, Vec ℤ (I i).n} (c : SP E (fun i ↦ .integerVector (f i))) :
    SP E (fun i ↦ .fractions (TrimodularIP.Short.integers (-(F i).cost (f i)))) := by
  have inv := b.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (h i).nonsingular)
  have mat : SP E (fun i ↦ .mat (overQ (IP.Lattice.numerator (F i).B * (F i).P))) := by
    refine (inv.snd.matrixMul p m).congr fun i ↦ congrArg Value.mat ?_
    exact Matrix.map_mul.symm
  have num : SP E (fun i ↦ .integerVector ((F i).cost (f i))) := by
    refine m.vector fun D k hj ↦ ?_
    exact ((c.pull k).dot ((mat.pull k).matrixColumn hj)).congr fun i ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_vecMul
        (IP.Lattice.numerator (F i.1).B * (F i.1).P) (f i.1) i.2).symm
  exact (negProgram num).both (m.vector fun D _ _ ↦
    (Run.oneQ D).congr fun _ ↦ by simp [TrimodularIP.Short.integers])

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end
