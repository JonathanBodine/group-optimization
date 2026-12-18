import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitImages
import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinFinish
import GroupOptimization.GroupConstrainedIP.Lemmas.EquationAlgorithmAndTrials
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxResult
import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Trials

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Claim 15.A. A false first bit reports an empty relaxation. On success the payload
contains the working-objective flag and an LP optimum (v,s). A false flag keeps
the original cost and has a dummy false payload. A true flag switches to zero and
carries the integral improving direction (y,r) of label zero in the last field.
Proximity concerns only the last coordinate s. -/
def LocalizationWithDirection (L : Labelling.{0} n) (g : L.G) (P : Vec ℚ n → ℚ → Prop)
    (cost : Vec ℚ n → ℚ → ℚ) (radius : ℕ) (out : Value) :=
  let feasible := fun (x : Vec ℤ n) (t : ℤ) ↦
    P (intVec ℚ x) t ∧ evaluate L.γ x + t • g = L.r
  (out = noResult ∧ ¬∃ x t, P x t) ∨
  ∃ (v : Fractions n) (s : Fractions 1) (zero : Bool) (saved : Value),
    out = withResult (.pair (.bit zero) (.pair (.pair (.fractions v) (.fractions s)) saved)) ∧
    P v.val (s.val 0) ∧
    (if zero then ∃ (y : Vec ℤ n) (r : ℤ),
        saved = .pair (.integerVector y) (.rat r) ∧ evaluate L.γ y + r • g = 0 ∧
        cost (intVec ℚ y) r < 0 ∧ ∀ x t, P x t → P (x + intVec ℚ y) (t+r)
      else saved = .bit false) ∧
    let w := fun x t ↦ if zero then 0 else cost x t
    (∀ x t, P x t → w v.val (s.val 0) ≤ w x t) ∧
    ((∃ x t, feasible x t) → ∃ x t, feasible x t ∧ |(t : ℚ) - s.val 0| ≤ radius ∧
      ∀ y r, feasible y r → w (intVec ℚ x) t ≤ w (intVec ℚ y) r)

section

open GroupOptimization.GroupConstrainedIP.Localization Certificates Circuits LP

variable {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ} {s D : ℕ}
  {J : Fin s → Fin n}

/-- Embed the adjugate of the pivot block on the chosen columns. -/
private def locatingLastCoordinate_aux_basis (h : Resign.Basis F J) :=
  (1 : Mat ℤ n n).submatrix id J * h.block.adjugate

/-- Write B for the pivot block and L for its embedded adjugate. The first
block gives FL = C adj(B), with entries bounded by row replacement. The second
block maps onto the kernel of F and acts there by det(B). Its variables are
free, so Lemma E.1 also detects unboundedness along that kernel. -/
private def locatingLastCoordinate_aux_matrix (h : Resign.Basis F J) : Mat ℤ n (s+n) :=
  let L := locatingLastCoordinate_aux_basis h
  (stack Lᵀ (h.block.det • (1 : Mat ℤ n n) - L * h.rows)ᵀ)ᵀ

private theorem locatingLastCoordinate_aux_det (h : Resign.Basis F J) : h.block.det ≠ 0 := by
  have hi : LinearIndependent ℚ (overQ h.block).row := (Greedy.order_spec _ _ h.rank).2
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  exact fun hz ↦ hd ((Int.cast_det _).symm.trans (by rw [hz, Int.cast_zero]))

private theorem locatingLastCoordinate_aux_kernel (h : Resign.Basis F J)
    (hr : (overQ F).rank = s) :
    F * (h.block.det • (1 : Mat ℤ n n) - locatingLastCoordinate_aux_basis h * h.rows) = 0 := by
  let C := F.submatrix id J
  have prod : F * locatingLastCoordinate_aux_basis h = C * h.block.adjugate := by
    rw [locatingLastCoordinate_aux_basis, ← Matrix.mul_assoc]
    exact congrArg (· * h.block.adjugate) (mul_submatrix_one (Equiv.refl _) J F)
  have col (j) : ∃ z, overQ C *ᵥ z = (overQ F).col j := by
    change (overQ F).col j ∈ LinearMap.range (overQ (F.submatrix id J)).mulVecLin
    rw [h.span hr, range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, prod, sub_eq_zero]
  ext i j
  obtain ⟨z, hz⟩ := col j
  have he : overQ h.block *ᵥ z = (overQ h.rows).col j :=
    funext fun k ↦ congrFun hz (h.row k)
  have hinv : overQ h.block.adjugate * overQ h.block =
      (h.block.det : ℚ) • (1 : Mat ℚ s s) := by
    rw [← castMM, adjugate_mul]
    ext
    simp only [overQ, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul,
      Int.cast_mul, Matrix.one_apply, apply_ite (Int.cast (R := ℚ)), Int.cast_one, Int.cast_zero]
  have eq : (overQ (C * h.block.adjugate * h.rows)).col j =
      (h.block.det : ℚ) • (overQ F).col j := by
    rw [castMM, castMM]
    change (overQ C * overQ h.block.adjugate) *ᵥ (overQ h.rows).col j = _
    rw [← he, mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.mul_smul, Matrix.mul_one,
      smul_mulVec, hz]
  exact Int.cast_injective (α := ℚ) ((Int.cast_mul _ _).trans (congrFun eq i).symm)

private theorem locatingLastCoordinate_aux_small (h : Resign.Basis F J)
    (hr : (overQ F).rank = s) (hd : RankMinors F D) (i : Fin p) (j : Fin (s+n)) :
    ((F * locatingLastCoordinate_aux_matrix h) i j).natAbs ≤ D := by
  cases j using Fin.addCases with
  | left j =>
    have eq : (F * locatingLastCoordinate_aux_matrix h) i (j.castAdd n) =
        (F * locatingLastCoordinate_aux_basis h) i j := by
      simp only [Matrix.mul_apply, locatingLastCoordinate_aux_matrix, transpose_apply, stack_left]
    have prod : F * (1 : Mat ℤ n n).submatrix id J = F.submatrix id J :=
      mul_submatrix_one (Equiv.refl _) J F
    have he : F.submatrix (Function.update h.row j i) J =
        h.block.updateRow j ((F.submatrix id J) i) := by
      ext k t
      by_cases e : k = j <;> simp [e, Resign.Basis.block]
    have hb := hd s hr.symm (Function.update h.row j i) J
    rw [he, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
      mulVec_transpose] at hb
    rw [eq, locatingLastCoordinate_aux_basis, ← Matrix.mul_assoc, prod]
    exact hb
  | right j =>
    have eq : (F * locatingLastCoordinate_aux_matrix h) i (j.natAdd s) =
        (F * (h.block.det • (1 : Mat ℤ n n) - locatingLastCoordinate_aux_basis h * h.rows)) i j := by
      simp only [Matrix.mul_apply, locatingLastCoordinate_aux_matrix, transpose_apply, stack_right]
    rw [eq, locatingLastCoordinate_aux_kernel h hr]
    simp

/-- Back substitution onto every original point, including when the rank is zero. -/
private theorem locatingLastCoordinate_aux_onto (h : Resign.Basis F J) :
    Function.Surjective (fun y ↦ overQ (locatingLastCoordinate_aux_matrix h) *ᵥ y) := by
  intro x
  let L := locatingLastCoordinate_aux_basis h
  let v := overQ h.rows *ᵥ x
  have eq : overQ (locatingLastCoordinate_aux_matrix h) *ᵥ Fin.append v x =
      overQ L *ᵥ v + overQ (h.block.det • (1 : Mat ℤ n n) - L * h.rows) *ᵥ x := by
    ext i
    simp only [overQ, Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, locatingLastCoordinate_aux_matrix,
      transpose_apply, stack_left, stack_right, Pi.add_apply, L]
  have cast : overQ (h.block.det • (1 : Mat ℤ n n) - L * h.rows) =
      (h.block.det : ℚ) • (1 : Mat ℚ n n) - overQ L * overQ h.rows := by
    rw [← castMM]
    ext
    simp only [overQ, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul,
      Int.cast_mul, Matrix.one_apply, apply_ite (Int.cast (R := ℚ)), Int.cast_one, Int.cast_zero,
      Matrix.sub_apply, Int.cast_sub]
  refine ⟨(h.block.det : ℚ)⁻¹ • Fin.append v x, ?_⟩
  dsimp only
  rw [mulVec_smul, eq, cast, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    show overQ h.rows *ᵥ x = v from rfl, add_sub_cancel,
    inv_smul_smul₀ (Int.cast_ne_zero.mpr (locatingLastCoordinate_aux_det h))]

private theorem locatingLastCoordinate_aux_border {P : Mat ℤ n s}
    (hp : Function.Surjective (fun y ↦ overQ P *ᵥ y)) :
    Function.Surjective (fun y ↦ overQ (Localization.border P 0) *ᵥ y) := by
  intro x
  obtain ⟨z, hz⟩ := hp (drop x)
  refine ⟨attach z (x (Fin.last n)), ?_⟩
  dsimp only at hz ⊢
  unfold overQ at hz
  rw [overQ, read_rat]
  rw [hz, show intVec ℚ (0 : Vec ℤ n) = 0 from by ext; simp [intVec], smul_zero, add_zero, eta]

private theorem locatingLastCoordinate_aux_bound {P : Mat ℤ n s}
    (hp : ∀ i j, ((F * P) i j).natAbs ≤ D) (i) (j : Fin s) :
    (((system F a l u * Localization.border P 0) i j.castSucc).natAbs.size ≤ D) := by
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt ?_ (Nat.lt_two_pow_self (n := D))
  cases i using Fin.addCases with
  | left i =>
    simpa [system, Matrix.mul_apply, Fin.sum_univ_castSucc, strips] using hp i j
  | right i =>
    cases i using Fin.addCases <;>
      simp only [system, Matrix.mul_apply, Fin.sum_univ_castSucc, stack_left, stack_right] <;>
      simp [edge]

/-- Pick one integral lift per unoriented circuit line. Only the image of a
lift needs to be bounded, since the original columns can be dependent. -/
private theorem locatingLastCoordinate_aux_images (hd : RankMinors F D) (a : Vec ℤ p) :
    ∃ V, Images (Localization.border F a) V ∧
      V.sup (fun v ↦ ((Localization.border F a *ᵥ v) (Fin.last p)).natAbs) ≤ D := by
  obtain ⟨r, K, hs, hf, hc⟩ := Distance.column_basis (realMat F)
  have hr : r = (overQ F).rank := hs.trans (Distance.columns_rank F)
  obtain ⟨V,hV,hb⟩ := circuitImages (Localization.border F a)
    (Localization.size (F.submatrix id K) a D) (fun f hg ↦
      Localization.lift (A := F) (D := D) a K hf hc (fun I ↦ hd _ hr I K) f (standardCircuit hg))
  refine ⟨V,hV,?_⟩
  simpa only [Localization.size, ite_true] using hb (Fin.last p)

private theorem locatingLastCoordinate_aux_near (L : Labelling.{0} n) (g : L.G)
    (hF : RankMinors F D) {v w : Vec ℚ (n+1)} (hv : valid F a b l u (toReal v))
    (hm : ∀ y, valid F a b l u y → toReal w ⬝ᵥ toReal v ≤ toReal w ⬝ᵥ y)
    (hne : ∃ x t, good F a b l u L g x t) :
    ∃ x t, good F a b l u L g x t ∧
      |(t : ℚ) - v (Fin.last n)| ≤ (((overQ F).rank + L.m) * D : ℕ) ∧
      ∀ y r, good F a b l u L g y r → evaluate w (attach x t) ≤ evaluate w (attach y r) := by
  obtain ⟨V, hV, hD⟩ := locatingLastCoordinate_aux_images hF a
  obtain ⟨x, t, hx⟩ := hne
  have prox := (proximityInTwoCoordinateSystems L.G _ w (attach L.γ g) L.r _ _ hv hm
    ⟨_, (int_iff x t).mpr hx⟩).2
  obtain ⟨z, ⟨hz, best⟩, near⟩ :=
    prox _ (Localization.border F a) _ _ V (fun y ↦ box y) hV
  refine ⟨drop z, z (Fin.last n), (int_iff _ _).mp (by rw [eta]; exact hz), ?_, ?_⟩
  · have hc : Fintype.card L.G = L.m :=
      (Fintype.card_congr L.e.symm).trans (Fintype.card_fin _)
    have hr : (overQ (Localization.border F a)).rank = (overQ F).rank + 1 :=
      (Distance.columns_rank _).symm.trans (Localization.rank F a)
    have h := near (Fin.last p)
    rw [lastReading, hr, hc, add_right_comm _ 1 L.m, Nat.add_sub_cancel] at h
    have h' := h.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hD))
    simp only [Pi.sub_apply, intVec, toReal, ratVec] at h'
    exact_mod_cast h'
  intro y r hy
  rw [eta]
  exact best _ ((int_iff y r).mpr hy)

/-- Bridge the rational comparisons of Lemma E.1 and the real minimum of Lemma E.3.
A strictly better real point would still improve with a rational threshold.
Farkas' alternative then supplies a rational point meeting that threshold. -/
private theorem locatingLastCoordinate_aux_real {A : Mat ℤ p n} {c x : Vec ℚ n}
    (h : ∀ y, overQ A *ᵥ y ≤ intVec ℚ b → c ⬝ᵥ x ≤ c ⬝ᵥ y) :
    ∀ z, region A b z → toReal c ⬝ᵥ toReal x ≤ toReal c ⬝ᵥ z := by
  intro z hz
  rw [cast_dot]
  by_contra! lt
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn lt
  let T := (overQ A).fromRows (Matrix.of fun _ : Fin 1 ↦ c)
  let r := Sum.elim (intVec ℚ b) (fun _ : Fin 1 ↦ q)
  have hn : ¬∃ y, T *ᵥ y ≤ r := by
    rintro ⟨y, hy⟩
    exact (Rat.cast_lt.mp hq').not_ge
      ((h y (fun i ↦ hy (.inl i))).trans (hy (.inr 0)))
  obtain ⟨w, hw, he, hw'⟩ := (T.not_exists_mulVec_le_iff r).mp hn
  let M := T.map (Rat.castHom ℝ)
  let v := fun i ↦ (r i : ℝ)
  have feasible : M *ᵥ z ≤ v := by
    rintro (i|i)
    · have e : M (.inl i) = realMat A i := by
        ext j
        simp [M, T, overQ, realMat]
      change M (.inl i) ⬝ᵥ z ≤ ((b i : ℚ) : ℝ)
      rw [e, Rat.cast_intCast]
      exact hz i
    exact hq.le
  apply ((M.not_exists_mulVec_le_iff v).mpr
    ⟨fun i ↦ (w i : ℝ), fun i ↦ Rat.cast_nonneg.mpr (hw i), ?_, ?_⟩) ⟨z, feasible⟩
  · ext j
    change ∑ i, (w i : ℝ) * (T i j : ℝ) = 0
    have e : ∑ i, w i * T i j = 0 := congrFun he j
    exact_mod_cast e
  change ∑ i, (w i : ℝ) * (r i : ℝ) < 0
  exact_mod_cast hw'

/-- Multiply displayed fractions by an integer matrix, retaining the common
denominator instead of requiring reduction of fractions. -/
private def locatingLastCoordinate_aux_mul (M : Mat ℤ n s) (x : Fractions s) : Fractions n :=
  ⟨M *ᵥ clearVec x, fun _ ↦ factor x, fun _ ↦ positive x⟩

private theorem locatingLastCoordinate_aux_val (M : Mat ℤ n s) (x : Fractions s) :
    (locatingLastCoordinate_aux_mul M x).val = overQ M *ᵥ x.val := by
  have eq := castVec M (clearVec x)
  rw [cleared, mulVec_smul] at eq
  ext i
  change (intVec ℚ (M *ᵥ clearVec x) i) / (factor x : ℚ) = _
  rw [eq, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (posQ x).ne']

private def locatingLastCoordinate_aux_output (m : ℕ) (ok fin : Bool)
    (x ray : Fractions (n+1)) :=
  let d := step m ray
  let saved := if fin then Value.bit false else
    .pair (.integerVector (drop d)) (.rat (d (Fin.last n)))
  if ok then withResult (.pair (.bit (!fin))
    (.pair (.pair (.fractions (front x)) (.fractions (back x))) saved)) else noResult

private theorem locatingLastCoordinate_aux_success (L : Labelling.{0} n) (g : L.G)
    (c : Fractions n) (ct : Fractions 1) (hd : RankMinors F D)
    (fin : Bool) (x ray : Fractions (n+1))
    (hx : overQ (system F a l u) *ᵥ x.val ≤ intVec ℚ (rhs b l u))
    (hk : if fin then ∀ y, overQ (system F a l u) *ᵥ y ≤ intVec ℚ (rhs b l u) →
        (plug c ct).val ⬝ᵥ x.val ≤ (plug c ct).val ⬝ᵥ y
      else overQ (system F a l u) *ᵥ ray.val ≤ 0 ∧ 0 < -(plug c ct).val ⬝ᵥ ray.val) :
    LocalizationWithDirection L g (ColumnRelaxed F a b l u) (cost c ct)
      (((overQ F).rank + L.m) * D) (locatingLastCoordinate_aux_output L.m true fin x ray) := by
  have hv : valid F a b l u (toReal x.val) := by
    have hf := real_feasible (A := system F a l u) hx
    rw [cast_int] at hf
    exact hf
  let w := if fin then (plug c ct).val else (0 : Vec ℚ (n+1))
  have hm : ∀ y, valid F a b l u y → toReal w ⬝ᵥ toReal x.val ≤ toReal w ⬝ᵥ y := by
    cases fin
    · simp [w]
    exact locatingLastCoordinate_aux_real hk
  have he (v t) : (if !fin then 0 else cost c ct v t) = w ⬝ᵥ attach v t := by
    cases fin <;> simp [w, cost_eq]
  let d := step L.m ray
  let saved := if fin then Value.bit false else
    .pair (.integerVector (drop d)) (.rat (d (Fin.last n)))
  refine .inr ⟨front x, back x, !fin, saved, rfl, ?_, ?_, ?_, ?_⟩
  · rw [← rat_valid, rejoin]
    exact hv
  · cases fin with
    | true => rfl
    | false =>
      obtain ⟨hr, hc⟩ := (show overQ (system F a l u) *ᵥ ray.val ≤ 0 ∧
        0 < -(plug c ct).val ⬝ᵥ ray.val from hk)
      obtain ⟨_, _, _, ⟨neg, move⟩, hz⟩ := Certificates.unbounded
        (A := system F a l u) (b := rhs b l u) (w := plug c ct) (X := x) (D := ray)
        (Localization.join L g) hx hr hc
      refine ⟨drop d, d (Fin.last n), rfl, ?_, ?_, fun v t h ↦ ?_⟩
      · rw [← Localization.eval, eta]
        exact hz
      · rw [← cost_eq, ← intCost, eta]
        change ratVec ℝ (plug c ct).val ⬝ᵥ intVec ℝ d < 0 at neg
        rw [← Distance.cast_cost] at neg
        exact_mod_cast neg
      have e : toReal (attach (v + intVec ℚ (drop d)) (t + (d (Fin.last n) : ℚ))) =
          toReal (attach v t) + (1 : ℝ) • intVec ℝ d := by
        ext i
        induction i using Fin.lastCases <;> simp [toReal, intVec, ratVec, drop]
      rw [← rat_valid, e]
      exact move _ (rat_valid.mpr h) 1 zero_le_one
  · intro v t h
    dsimp only
    rw [he, he, rejoin]
    have le := hm (toReal (attach v t)) (rat_valid.mpr h)
    rwa [cast_dot, cast_dot, Rat.cast_le] at le
  intro hne
  obtain ⟨v, t, hf, near, best⟩ := locatingLastCoordinate_aux_near L g hd hv hm hne
  refine ⟨v, t, hf, near, fun y r hy ↦ ?_⟩
  dsimp only
  rw [he, he, ← intCost, ← intCost]
  exact best y r hy

private def locatingLastCoordinate_aux_raw (ok fin : Bool) (x d : Fractions s) :=
  Value.pair (.pair (.bit ok) (.bit fin)) (if ok then
    if fin then .fractions x else .pair (.fractions x) (.fractions d)
    else .bit false)

/-- Read the three cases of Lemma E.1. The transpose changes the objective,
and the same integral substitution decodes both a point and a ray. -/
private theorem locatingLastCoordinate_aux_decode (L : Labelling.{0} n) (g : L.G)
    (c : Fractions n) (ct : Fractions 1) (hd : RankMinors F D)
    (T : Mat ℤ (n+1) s) (ht : Function.Surjective (fun y ↦ overQ T *ᵥ y)) {out : Value}
    (ho : ArbitraryColumnReply (system F a l u * T) (whole (rhs b l u)).val
      (opposite (locatingLastCoordinate_aux_mul Tᵀ (plug c ct))).val out) :
    ∃ (ok fin : Bool) (x d : Fractions s), out = locatingLastCoordinate_aux_raw ok fin x d ∧
      LocalizationWithDirection L g (ColumnRelaxed F a b l u) (cost c ct)
        (((overQ F).rank + L.m) * D) (locatingLastCoordinate_aux_output L.m ok fin
          (locatingLastCoordinate_aux_mul T x) (locatingLastCoordinate_aux_mul T d)) := by
  rw [whole_val, opposite_val, locatingLastCoordinate_aux_val] at ho
  let A := system F a l u
  let r := intVec ℚ (rhs b l u)
  let w := (plug c ct).val
  have eq (y) : overQ (A * T) *ᵥ y = overQ A *ᵥ (overQ T *ᵥ y) := by
    rw [castMM, mulVec_mulVec]
  have cost (y) : -(overQ Tᵀ *ᵥ w) ⬝ᵥ y = -(w ⬝ᵥ (overQ T *ᵥ y)) := by
    change -((overQ T)ᵀ *ᵥ w) ⬝ᵥ y = _
    rw [neg_dotProduct, mulVec_transpose, dotProduct_mulVec]
  rcases ho with ⟨he, hn⟩ | ⟨x, hx, more⟩
  · refine ⟨false, false, whole 0, whole 0, he, .inl ⟨rfl, ?_⟩⟩
    rintro ⟨v, t, h⟩
    obtain ⟨z, hz⟩ := ht (attach v t)
    dsimp only at hz
    apply hn
    refine ⟨z, ?_⟩
    change overQ (A * T) *ᵥ z ≤ r
    rw [eq, hz]
    have hf : realMat A *ᵥ toReal (attach v t) ≤ intVec ℝ (rhs b l u) := rat_valid.mpr h
    rw [cast_mul, ← show toReal r = intVec ℝ (rhs b l u) from cast_int _, cast_le] at hf
    exact hf
  have hv : overQ A *ᵥ (locatingLastCoordinate_aux_mul T x).val ≤ r := by
    rw [locatingLastCoordinate_aux_val, ← eq]
    exact hx
  rcases more with ⟨he, best⟩ | ⟨d, he, hd', hc⟩
  · refine ⟨true, true, x, x, he, locatingLastCoordinate_aux_success L g c ct hd _ _ _ hv ?_⟩
    intro y hy
    obtain ⟨z, hz⟩ := ht y
    dsimp only at hz
    have le := best z (by change overQ (A * T) *ᵥ z ≤ r; rw [eq, hz]; exact hy)
    rw [cost, cost, hz, neg_le_neg_iff] at le
    rw [locatingLastCoordinate_aux_val]
    exact le
  refine ⟨true, false, x, d, he, locatingLastCoordinate_aux_success L g c ct hd _ _ _ hv ?_⟩
  constructor
  · rw [locatingLastCoordinate_aux_val, ← eq]
    exact hd'
  rw [cost] at hc
  rw [locatingLastCoordinate_aux_val, neg_dotProduct]
  exact hc

variable {Ω : Type*} {E : Env Ω} {N S P : Ω → ℕ}
    {M : ∀ i, Mat ℤ (N i) (S i)} {X : ∀ i, Fractions (S i)}

private theorem locatingLastCoordinate_aux_mulProgram
    (hm : SP E (fun i ↦ .integerMatrix (M i))) (hx : SP E (fun i ↦ .fractions (X i))) :
    SP E (fun i ↦ .fractions (locatingLastCoordinate_aux_mul (M i) (X i))) := by
  exact (hm.matrixVecZ (clearProgram hx)).both
    (hm.len.vector fun _ l _ ↦ (factors hx).pull l)

/-- Compute the two blocks by selecting pivot rows and columns and multiplying
integer matrices. No inverse denominators enter the LP matrix. -/
private theorem locatingLastCoordinate_aux_matrixProgram {A : ∀ i, Mat ℤ (P i) (N i)}
    {J : ∀ i, Fin (S i) → Fin (N i)} (h : ∀ i, Resign.Basis (A i) (J i))
    (ha : SP E (fun i ↦ .integerMatrix (A i))) (hn : SP E (fun i ↦ .idx (N i)))
    (hj : SP E (fun i ↦ .indices fun j ↦ (J i j).val)) :
    SP E (fun i ↦ .integerMatrix (locatingLastCoordinate_aux_matrix (h i))) := by
  have m : SP E (fun i ↦ .mat (overQ (A i))) := ha
  have sub : SP E (fun i ↦ .mat (overQ ((A i).submatrix id (J i)))) := m.pickColumns hj
  have r := sub.greedyOrder sub.len.empty (fun i ↦ (h i).rank)
  have block : SP E (fun i ↦ .mat (overQ (h i).block)) := sub.pickRows r
  have rows : SP E (fun i ↦ .integerMatrix (h i).rows) := m.pickRows r
  have hd : SP E (fun i ↦ .rat (h i).block.det) :=
    block.determinant.congr fun i ↦ congrArg Value.rat (Int.cast_det _).symm
  have adj : SP E (fun i ↦ .integerMatrix (h i).block.adjugate) :=
    block.adjugateZ fun i ↦ locatingLastCoordinate_aux_det (h i)
  have one : SP E (fun i ↦ .mat (overQ (1 : Mat ℤ (N i) (N i)))) :=
    hn.identityMatrix.congr fun i ↦ congrArg Value.mat (by ext; simp [overQ, Matrix.one_apply])
  have sel : SP E (fun i ↦ .integerMatrix ((1 : Mat ℤ (N i) (N i)).submatrix id (J i))) :=
    one.pickColumns hj
  let L := fun i ↦ locatingLastCoordinate_aux_basis (h i)
  have hl : SP E (fun i ↦ .integerMatrix (L i)) := Intervals.product sel adj hj.len
  have hr : SP E (fun i ↦ .integerMatrix ((h i).block.det • (1 : Mat ℤ (N i) (N i)) -
      L i * (h i).rows)) := by
    have left := Intervals.scale (M := fun i ↦ (1 : Mat ℤ (N i) (N i))) one hd
    have right := Intervals.product hl rows hn
    refine hn.vec fun _ l hi ↦ ?_
    exact ((left.pull l).get (i := fun i ↦ i.2) hi).subHeights
      ((right.pull l).get (i := fun i ↦ i.2) hi)
  exact Intervals.transposeCode
    (stackProgram (Intervals.transposeCode hl hj.len) (Intervals.transposeCode hr hn)) hn

private theorem locatingLastCoordinate_aux_borderProgram
    (hm : SP E (fun i ↦ .integerMatrix (M i))) (hs : SP E (fun i ↦ .idx (S i))) :
    SP E (fun i ↦ .integerMatrix (Localization.border (M i) 0)) := by
  have top := stripsProgram hm (zeroProgram hm.len)
  have lastRow := attachProgram (zeroProgram hs) (t := fun _ ↦ 1)
    ((Run.oneQ E).congr fun _ ↦ by simp)
  have bottom : SP E (fun i ↦ .integerMatrix (Matrix.of fun _ : Fin 1 ↦
      attach (0 : Vec ℤ (S i)) 1)) := (Run.one E).vec fun _ l _ ↦ lastRow.pull l
  refine (stackProgram top bottom).congr fun i ↦ congrArg Value.integerMatrix ?_
  ext j k
  induction j using Fin.lastCases with
  | last =>
    rw [show Fin.last (N i) = (0 : Fin 1).natAdd (N i) from rfl, stack_right,
      show (0 : Fin 1).natAdd (N i) = Fin.last (N i) from rfl, Localization.unit]
    induction k using Fin.lastCases <;> simp
  | cast j =>
    rw [Localization.row, show j.castSucc = j.castAdd 1 from rfl, stack_left]
    rfl

private def locatingLastCoordinate_aux_transform (I : Localization.Task) :=
  Localization.border (locatingLastCoordinate_aux_matrix (Resign.indices_basis I.F)) 0

private def locatingLastCoordinate_aux_input (I : Localization.Task) :=
  let T := locatingLastCoordinate_aux_transform I
  lpInput (system I.F I.a I.l I.u * T) (whole (rhs I.b I.l I.u))
    (opposite (locatingLastCoordinate_aux_mul Tᵀ (plug I.c I.ct))) I.D

private theorem locatingLastCoordinate_aux_prepare :
    Act Localization.Task.env (fun I ↦ .pair (.integerMatrix (locatingLastCoordinate_aux_transform I))
      (locatingLastCoordinate_aux_input I)) := by
  let E := Localization.Task.env
  have arg : Act E Localization.Task.src := Act.arg _ rfl
  apply Act.begin (E := E) (fun _ ↦ rfl) arg arg.snd.snd.snd.fst (fun _ ↦ Nat.one_pos)
  have q : SP E Localization.Task.src := Run.arg _
  have r := q.fst.snd
  have t := q.snd.snd.snd
  have hb : SP E (fun I ↦ .integerVector I.b) := by
    have f := r.snd.snd.fst
    exact f.len.vector fun _ l hi ↦ ((f.pull l).get (i := fun i ↦ i.2) hi).snd
  have hn := r.snd.snd.snd.fst.len
  have tr : SP E (fun I ↦ .mat (overQ I.F)ᵀ) := Intervals.transposeCode r.fst hn
  have hj := tr.greedyOrder tr.len.empty (fun I ↦ Matrix.rank_transpose (overQ I.F))
  have hp := locatingLastCoordinate_aux_matrixProgram
    (fun I : Localization.Task ↦ Resign.indices_basis I.F) r.fst hn hj
  have hs := hj.len.add hn
  have ht : SP E (fun I ↦ .integerMatrix (locatingLastCoordinate_aux_transform I)) :=
    locatingLastCoordinate_aux_borderProgram hp hs
  have ha := systemProgram r.fst hn q.snd.snd.fst t.snd.snd.fst t.snd.snd.snd
  have mat := Intervals.product ha ht (hs.add (Run.one E))
  have b := rhsProgram hb t.snd.snd.fst t.snd.snd.snd
  have hw : SP E (fun I ↦ .fractions (whole (rhs I.b I.l I.u))) := by
    refine b.both (b.len.vector fun F _ _ ↦ ?_)
    exact (Run.oneQ F).congr fun _ ↦ by simp [whole]
  have c := locatingLastCoordinate_aux_mulProgram
    (Intervals.transposeCode ht (hs.add (Run.one E))) (plugProgram r.snd.snd.snd t.fst)
  exact ht.both (q.snd.fst.both (mat.both (hw.both ((negProgram c.fst).both c.snd))))

private theorem locatingLastCoordinate_aux_emit
    {T : ∀ i, Mat ℤ (N i+1) (S i)} {m : Ω → ℕ}
    {ok fin : Ω → Bool} {x d : ∀ i, Fractions (S i)}
    (ht : SP E (fun i ↦ .integerMatrix (T i))) (hn : SP E (fun i ↦ .idx (N i)))
    (hm : SP E (fun i ↦ .idx (m i)))
    (hz : SP E (fun i ↦ locatingLastCoordinate_aux_raw (ok i) (fin i) (x i) (d i))) :
    SP E (fun i ↦ locatingLastCoordinate_aux_output (m i) (ok i) (fin i)
      (locatingLastCoordinate_aux_mul (T i) (x i))
      (locatingLastCoordinate_aux_mul (T i) (d i))) := by
  unfold locatingLastCoordinate_aux_raw at hz
  apply hz.fst.fst.holds.branchOn
  · intro D l
    apply (hz.fst.snd.holds.pull l).branchOn
    · intro F r
      have hx : SP F (fun i ↦ .fractions (x i.1.1)) :=
        (hz.snd.pull (r.trans l)).congr fun i ↦ by simp only [i.1.2, i.2, ite_true]
      have pt := locatingLastCoordinate_aux_mulProgram (ht.pull (r.trans l)) hx
      have display := splitProgram (hn.pull (r.trans l)) (Run.no F) pt
      exact ((Run.yes F).both ((Run.no F).both (display.snd.snd.both (Run.no F)))).congr
        fun i ↦ by rw [i.1.2, i.2]; rfl
    intro F r
    have both : SP F (fun i ↦ .pair (.fractions (x i.1.1)) (.fractions (d i.1.1))) :=
      (hz.snd.pull (r.trans l)).congr fun i ↦ by
        simp only [i.1.2, i.2, ite_true, Bool.false_eq_true, ite_false]
    have pt := locatingLastCoordinate_aux_mulProgram (ht.pull (r.trans l)) both.fst
    have ray := locatingLastCoordinate_aux_mulProgram (ht.pull (r.trans l)) both.snd
    have n := hn.pull (r.trans l)
    have dir := stepProgram (hm.pull (r.trans l)) ray
    have display := splitProgram n (Run.yes F) pt
    have first : SP F (fun i ↦ .integerVector (drop (step (m i.1.1)
        (locatingLastCoordinate_aux_mul (T i.1.1) (d i.1.1))))) :=
      n.vec fun _ k hi ↦ (dir.pull k).get (i := fun i ↦ i.2.castSucc) hi
    have last := dir.get (i := fun i ↦ Fin.last (N i.1.1)) n
    exact ((Run.yes F).both ((Run.yes F).both (display.snd.snd.both (first.both last)))).congr
      fun i ↦ by rw [i.1.2, Bool.eq_false_iff.mpr i.2]; rfl
  intro D _
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [Bool.eq_false_iff.mpr i.2]; rfl

private theorem locatingLastCoordinate_aux_run :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Localization.Task,
      Runs q d e I.N I.src (LocalizationWithDirection I.L I.g (ColumnRelaxed I.F I.a I.b I.l I.u)
        (cost I.c I.ct) (((overQ I.F).rank + I.L.m) * I.D)) := by
  let E := Localization.Task.env
  let T := locatingLastCoordinate_aux_transform
  let size := fun I : Localization.Task ↦ I.p + (1+1) + ((overQ I.F).rank + I.n) + 1 + I.D
  have time : Time Localization.Task.N size := by
    apply (Small.base.add (Small.base.add (.const 3))).mono
    intro I
    have hr : (overQ I.F).rank ≤ I.n := by simpa using (overQ I.F).rank_le_card_width
    unfold Localization.Task.N size
    omega
  obtain ⟨q, d, e, run⟩ := lpWithOneArbitraryColumn
  choose t out exec _ ht hb spec using fun I : Localization.Task ↦
    run _ _ I.D (system I.F I.a I.l I.u * T I) (whole (rhs I.b I.l I.u))
      (opposite (locatingLastCoordinate_aux_mul (T I)ᵀ (plug I.c I.ct)))
      (locatingLastCoordinate_aux_bound
        (locatingLastCoordinate_aux_small (Resign.indices_basis I.F) rfl I.bound))
  choose ok fin x ray raw post using fun I : Localization.Task ↦
    locatingLastCoordinate_aux_decode I.L I.g I.c I.ct I.bound (T I)
      (locatingLastCoordinate_aux_border (locatingLastCoordinate_aux_onto
        (Resign.indices_basis I.F))) (a := I.a) (b := I.b) (l := I.l) (u := I.u) (spec I)
  have reply : Act E (fun I ↦ .pair (.integerMatrix (T I))
      (locatingLastCoordinate_aux_raw (ok I) (fin I) (x I) (ray I))) := by
    obtain ⟨_, prep⟩ := locatingLastCoordinate_aux_prepare
    have width : Small Localization.Task.N E.pre
        (fun I ↦ (locatingLastCoordinate_aux_input I).width) := prep.out.second.out.2
    refine ⟨_, prep.comp (prep.out.first.pair
      (prep.out.second.comp (q := q) ⟨t, ?_, ?_, ?_⟩))⟩
    · intro I
      dsimp only
      rw [← raw I]
      exact exec I
    · exact ((time.add (.const 2)).pow d).mono fun I ↦ by simpa only [one_mul] using ht I
    exact (((time.of_time.add width).add (.const 2)).pow e).mono fun I ↦ by
      simpa only [one_mul, size, locatingLastCoordinate_aux_input, T] using hb I
  have arg : Act E Localization.Task.src := Act.arg _ rfl
  obtain ⟨_, start⟩ := arg.pair reply
  let src := fun I : Localization.Task ↦ Value.pair I.src
    (.pair (.integerMatrix (T I)) (locatingLastCoordinate_aux_raw (ok I) (fin I) (x I) (ray I)))
  let H : Env Localization.Task := ⟨fun _ ↦ silent, E.N, src, E.pre, start.out.1, start.out.2⟩
  let result := fun I : Localization.Task ↦ locatingLastCoordinate_aux_output I.L.m (ok I) (fin I)
    (locatingLastCoordinate_aux_mul (T I) (x I)) (locatingLastCoordinate_aux_mul (T I) (ray I))
  have finish : Act H result := by
    have a : Act H src := Act.arg H rfl
    apply Act.begin (E := H) (fun _ ↦ rfl) a a.fst.snd.snd.snd.fst (fun _ ↦ Nat.one_pos)
    have z : SP H src := Run.arg _
    exact locatingLastCoordinate_aux_emit z.snd.fst z.fst.fst.snd.snd.snd.snd.fst.len
      z.fst.fst.fst.fst.len z.snd.snd
  obtain ⟨_, finish⟩ := finish
  exact Act.finish (N := Localization.Task.N) (src := Localization.Task.src)
    (h := Localization.Task.words) (y := result) ⟨_, start.comp finish⟩ post

end

/-- Claim 15.A (Locating the last coordinate). In the proof of Theorem 15.1 use the
original objective until an improving direction is saved in the reply, then use zero. Report an empty
relaxation or find an LP optimum with last coordinate t*. If (15.1) is feasible, some
integer optimum for the working objective satisfies |t − t*| ≤ (s + m)D. -/
theorem locatingLastCoordinate :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n D : ℕ) (L : Labelling.{0} n) (F : Mat ℤ p n)
      (a b : Vec ℤ p) (c : Fractions n) (ct : Fractions 1) (g : L.G) (l u : Option ℤ),
      1 ≤ D → RankMinors F D →
      let cost := fun x t ↦ c.val ⬝ᵥ x + ct.val 0 * t
      let radius := ((overQ F).rank + L.m) * D
      Runs q d e (p+n+L.m+D) (localizationInput L F a b D c ct g l u)
        (LocalizationWithDirection L g (ColumnRelaxed F a b l u) cost radius) := by
  obtain ⟨q, d, e, run⟩ := locatingLastCoordinate_aux_run
  refine ⟨q, d, e, ?_⟩
  intro p n D L F a b c ct g l u _ hd
  exact run ⟨p, n, D, L, F, a, b, c, ct, g, l, u, hd⟩

/-- Claim 15.B (Deleted columns). In the bounded case of Proposition 15.2 fix the rank
bound h and entry bound Φ ≥ ω. Given the j deleted columns with their labels, costs
and intervals, list all attainable contributions, each with a cheapest witness.
The program reads the original column count n and a width bound W as indices.
For fixed G its cost is polynomial in the original dimensions and W. -/
theorem deletedColumnValues (h ω : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) :
    0 < h → 1 ≤ ω → (∀ p n, (ω : ℤ) ≤ columnBound Φ p n) →
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e : ℕ,
      ∀ (p n j W : ℕ) (L : Labelling.{0} j) (A : Mat ℤ p j) (c : Fractions j)
        (l u : Vec ℤ j), j ≤ n → (L.G ≃+ G) → (overQ A).rank ≤ h →
        (∀ i a, |A i a| ≤ columnBound Φ p n) → (∀ i, u i - l i ≤ (W : ℤ)) →
        let block := boxInput L c A (some ∘ l) (some ∘ u) (fun _ ↦ none) (fun _ ↦ none)
        let input := Value.pair (.pair (.idx n) (.idx W)) block
        Runs q d e (p + n + L.m + W) input (ContributionList L A c.val l u) := by
  intro _ _ _
  obtain ⟨q,d,e,hs⟩ := Columns.Box.solve h Φ
  refine ⟨q,fun G _ _ ↦ ⟨d,e,?_⟩⟩
  intro p n j W L A c l u hj _ hr ha hw
  exact hs ⟨p,n,j,W,L,A,c,⟨l,u⟩,hj,hr,ha,hw⟩

open IP.Near Circuits

namespace Deleted

/-- Proposition 15.2 and Claim 15.C. The deleted rows restricted to Jᶜ have rank
at most k. Restoring any one of them gives the minor bound ω. Thus K bounds the
minors on Jᶜ and serves as the height bound in step (d). -/
def K (k ω : ℕ) := k.factorial * ω ^ k

/-- Proposition 15.2 and Claim 15.C. The deleted columns have rank at most h.
With all entries bounded by Φ, expanding along those columns gives the minor
bound D′ used to restrict the intervals on (x, Ax) in Corollary E.4. -/
def D' (p h k ω Φ : ℕ) := K k ω * (1 + p * Φ) ^ h

end Deleted

open Deleted

/-- Mathematical implication in Claim 15.C for arbitrary answers satisfying the
pointwise guarantee of Lemma G.1. -/
theorem correctPairsOfGuarantee :
    ∀ (A : Mat ℤ p n) (h k ω Φ : ℕ), 0 < h → 0 < k → 0 < ω → ω ≤ Φ →
      (∀ i j, (A i j).natAbs ≤ Φ) → (∃ J R, CorrectPair A h k ω J R) →
      (∃ J R, RetainedPair A h k J R ∧ CorrectPair A h k ω J R) ∧
      (∀ J R, CorrectPair A h k ω J R →
        ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
        ∀ v, BlockDirection A J R v → ∀ i, ((E' A J R basis *ᵥ v) i).natAbs ≤ ω) ∧
      ∀ J R, RetainedPair A h k J R →
      ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
        ∀ (B : Box p n) z trial, B.WidthBound (D' p h k ω Φ) → Listed A J B z →
          Trials A J R basis (K k ω) B z trial →
          (CorrectPair A h k ω J R → OptimalAnswer A J R basis B z trial) ∧
          SafeAnswers A J R basis B z trial := by
  intro A h k ω Φ _ _ ho _ _ hp
  obtain ⟨J,R,hc⟩ := hp
  refine ⟨keepClosed hc ho,?_,?_⟩
  · intro J R hJ r basis _ v hv i
    exact bound_component hJ (basis i) hv
  intro J R _ r basis hb B z trial _ _ ht
  exact ⟨fun hJ ↦ optimal hb ht (trials_bound hJ ho hb),safe hb ht⟩

namespace Deleted

variable (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p))
variable {r : ℕ} (basis : Fin r → R)

/-- Proof of Proposition 15.2, step (d). Number y with the retained variables first, in increasing
column order, followed by the p row coordinates. Use this order also in (2.1). -/
def trialOrder : Fin (Jᶜ.card + p) ≃ (↥(Jᶜ) ⊕ Fin p) :=
  -- The inverse sends a retained column to its position in Jᶜ and row i to |Jᶜ| + i.
  let retained := (Jᶜ.orderIsoOfFin rfl).toEquiv
  let rows := Equiv.refl (Fin p)
  finSumFinEquiv.symm.trans (Equiv.sumCongr retained rows)

/-- Proof of Proposition 15.2, step (d). Read both blocks of a returned trial vector
in the same order used for the shifted box and the equations. -/
def readTrial (x : Vec ℤ (Jᶜ.card + p)) : Y (p := p) J :=
  let position := (trialOrder (p := p) J).symm
  let retainedPosition := fun j : ↥(Jᶜ) ↦ position (.inl j)
  let rowPosition := fun i : Fin p ↦ position (.inr i)
  Sum.elim (x ∘ retainedPosition) (x ∘ rowPosition)

/-- Proposition 15.2, step (d). Copy the working cost fractions onto the identity
coordinates S. Each of the p row coordinates has cost 0/1. -/
def extendedCost (B : Box p n) : Fractions (Jᶜ.card + p) :=
  let order := trialOrder (p := p) J
  let num := Sum.elim (fun i : ↥(Jᶜ) ↦ B.c.num i) (fun _ : Fin p ↦ (0 : ℤ))
  let den : (↥(Jᶜ) ⊕ Fin p) → {d : ℕ // 0 < d} :=
    Sum.elim (fun i ↦ ⟨B.c.den i, B.c.pos i⟩) (fun _ ↦ ⟨1, Nat.one_pos⟩)
  ⟨num ∘ order, fun i ↦ (den (order i)).val, fun i ↦ (den (order i)).property⟩

/-- Proposition 15.2, steps (b) and (d). Extend the retained labels by zero on
the row coordinates and subtract the label of the deleted assignment z. -/
def extendedLabelling (B : Box p n) (z : J → ℤ) : Labelling.{0} (Jᶜ.card + p) :=
  let γ := Sum.elim (fun i : ↥(Jᶜ) ↦ B.L.γ i) (fun _ : Fin p ↦ (0 : B.L.G))
  let target := B.L.r - ∑ i, z i • B.L.γ i
  ⟨B.L.m, B.L.G, B.L.add, B.L.e, γ ∘ trialOrder J, target⟩

/-- Proposition 15.2, steps (b) and (d). Subtract the deleted contribution from
the row intervals only, then subtract the implied error e from both blocks. -/
def shiftedBox (B : Box p n) (z : J → ℤ) (e : Y (p := p) J) :=
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let lo := Sum.elim (fun i : ↥(Jᶜ) ↦ B.l i) (B.a - shift) - e
  let hi := Sum.elim (fun i : ↥(Jᶜ) ↦ B.u i) (B.b - shift) - e
  (lo ∘ trialOrder J, hi ∘ trialOrder J)

/-- Proposition 15.2, step (d). Supply H₀y = 0 in the shifted box with the
working cost and labels on y_S. All arrays follow the same trial order. -/
def shiftedInstance (B : Box p n) (z : J → ℤ) (e : Y (p := p) J) : Center.Data :=
  let (lo, hi) := shiftedBox A J B z e
  let H₀ := (initial A J R).submatrix id (trialOrder J)
  ⟨p, Jᶜ.card + p, extendedLabelling J B z, ⟨H₀, 0, some ∘ lo, some ∘ hi⟩, extendedCost J B⟩

/-- Proof of Proposition 15.2, step (d). The ordered equations E′y_S = τ have zero coefficients
outside S. Each integral target is supplied with denominator one. -/
def trialRows (τ : Vec ℤ r) (i : Fin r) : OrderedRow (Jᶜ.card + p) :=
  ⟨Sum.elim ((E' A J R basis) i) (fun _ : Fin p ↦ 0) ∘ trialOrder J, τ i, 1, Nat.one_pos⟩

/-- Proof of Proposition 15.2, step (d). Skip exactly the tuples with nonintegral implied error.
For every other enumerated tuple charge a guarded run of Lemma G.1 on the shifted
instance, with D = K and the original width index. The answer uses the same order as y. -/
def ExecutedTrials (q : Trial.Program) (d b K D' : ℕ) (B : Box p n) (z : J → ℤ)
    (trial : Vec ℤ r → Option (Y (p := p) J)) :=
  let width := B.widthIndex D'
  ∀ τ, Enumerated A J R basis B τ →
    let error := ImpliedError A J R basis τ
    ((¬∃ e, error e) → trial τ = none) ∧
    ∀ e, error e →
      ∃ answer, Trial.Run q d b (shiftedInstance A J R B z e) (trialRows A J R basis τ)
        K width answer ∧ trial τ = answer.map (readTrial J)

end Deleted

/-- Claim 15.C. The bound on the error rows for a correct pair holds for every
choice of basis and every circuit direction of the block matrix. -/
def ErrorRowBound (A : Mat ℤ p n) (ω : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
    ∀ v, BlockDirection A J R v → ∀ i, ((E' A J R basis *ᵥ v) i).natAbs ≤ ω

/-- Proof of Proposition 15.2, step (d). Run the guarded trials for each listed shift
and error basis. Claim 15.C guarantees safety on every retained pair and optimization
or failure for the whole family on a correct pair. -/
def StepDTrials (q : Trial.Program) (G : Type) [AddCommGroup G] (d b : ℕ)
    (A : Mat ℤ p n) (h k ω : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) (K D' : ℕ) :=
  ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
    ∀ (B : Box p n) z, (B.L.G ≃+ G) → B.WidthBound D' → Listed A J B z →
      ∃ trial, ExecutedTrials A J R basis q d b K D' B z trial ∧
        SafeAnswers A J R basis B z trial ∧
        (CorrectPair A h k ω J R → OptimalAnswer A J R basis B z trial)

section

variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)}
  {h k r : ℕ} {basis : Fin r → R} {B : Box p n} {z : J → ℤ}
  {τ : Vec ℤ r} {e : Y (p := p) J}

/-- The initial equations are TU even when a retained pair fails the restored-row test. -/
private theorem correctPairs_aux_initial (hr : RetainedPair A h k J R) :
    TotallyUnimodular (initial A J R) := by
  have hm : AllMinors (lowerBlock A J R) 1 := by
    apply Extra.with_zero_rows (Extra.tu_all hr.2.2.2)
    intro i
    by_cases hi : i ∈ R
    · right
      ext j
      simp [lowerBlock, hi]
    exact Or.inl ⟨⟨i, Finset.mem_compl.mpr hi⟩, funext fun j ↦ by
      simp [lowerBlock, hi, IP.Near.restrict]⟩
  apply (Matrix.fromCols_one_isTotallyUnimodular_iff _).mpr
  intro t f g _ _
  rw [sign_iff_abs_le, ← Int.natCast_natAbs]
  have hs := Extra.signed hm (fun _ ↦ -1) (fun _ ↦ rfl)
  have eq : (Matrix.of fun i j ↦ -1 * lowerBlock A J R i j) = -lowerBlock A J R := by
    ext
    simp
  simpa only [eq, Nat.cast_one] using Int.ofNat_le.mpr (hs t f g)

private theorem correctPairs_aux_size (hr : RetainedPair A h k J R)
    (hb : ErrorBasis A J R basis) : r ≤ k := by
  have hs : (overQ (E' A J R basis)).rank ≤ (overQ (IP.Near.restrict A R Jᶜ)).rank :=
    (overQ (IP.Near.restrict A R Jᶜ)).rank_submatrix_le basis id
  rw [rank_eq_finrank_span_row, finrank_span_eq_card hb.1, Fintype.card_fin] at hs
  exact hs.trans hr.2.2.1

private theorem correctPairs_aux_width {D : ℕ} (hw : B.WidthBound D) (z : J → ℤ)
    (e : Y (p := p) J) (i : Fin (Jᶜ.card + p)) :
    (shiftedBox A J B z e).2 i - (shiftedBox A J B z e).1 i ≤ B.widthIndex D := by
  simp only [shiftedBox, Function.comp_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
  cases trialOrder (p := p) J i with
  | inl j => exact hw.1 j
  | inr j =>
    simp only [Sum.elim_inr, Pi.sub_apply, sub_sub_sub_cancel_right]
    exact hw.2 j

/-- Reordering the coordinates permutes the ordered lists of rows in the height. -/
private theorem correctPairs_aux_height {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    (T : Matrix ι κ ℤ) (σ : α ≃ ι) :
    μ (columns (T.submatrix σ id)) = μ (columns T) := by
  obtain ⟨s, f, _, hi, hs⟩ := Distance.column_basis (realMat T)
  let C := T.submatrix id f
  let U := C.submatrix σ id
  have hc : MinorBounds.Full C := hi
  have ht : columns C = columns T := hs
  have hu : MinorBounds.Full U := by
    apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ σ.symm)
    have eq : LinearMap.funLeft ℝ ℝ σ.symm ∘ (realMat U).col = (realMat C).col := by
      ext i j
      exact congrArg ((realMat C).col i) (σ.apply_symm_apply j)
    rw [eq]
    exact hc
  have reindex {β : Type} [Fintype β] (M : Matrix ι β ℤ) :
      columns (M.submatrix σ id) = (columns M).map (LinearMap.funLeft ℝ ℝ σ) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
    rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  have he : columns U = columns (T.submatrix σ id) := by
    rw [show columns U = _ from reindex C, ht, reindex T]
  rw [← he, ← ht, hu.mu_eq, hc.mu_eq]
  apply MinorBounds.normalizedMax_eq (a := 1) (b := 1) one_ne_zero one_ne_zero
  · exact fun g _ ↦ ⟨σ ∘ g, rfl⟩
  intro g _
  refine ⟨σ.symm ∘ g, ?_⟩
  have eq : σ ∘ (σ.symm ∘ g) = g := funext fun j ↦ σ.apply_symm_apply (g j)
  simp [MinorBounds.magn, MinorBounds.orderedDet, U, eq]

private theorem correctPairs_aux_prefix {D : ℕ} (hb : TrialBounds A J R basis D)
    (τ : Vec ℤ r) :
    OrderedRow.PrefixBounds ((initial A J R).submatrix id (trialOrder J))
      (trialRows A J R basis τ) D := by
  intro i hi
  have eq : OrderedRow.H ((initial A J R).submatrix id (trialOrder J))
      (trialRows A J R basis τ) i hi =
      (Deleted.H A J R basis i hi).submatrix id (trialOrder J) := by
    ext (a|a) j
    · rfl
    change Sum.elim _ _ (trialOrder J j) = (_ : Matrix _ _ ℤ) _ (trialOrder J j)
    cases trialOrder (p := p) J j <;> rfl
  rw [eq, transpose_submatrix, correctPairs_aux_height]
  exact hb i hi

private theorem correctPairs_aux_unique (hb : ErrorBasis A J R basis)
    {e' : Y (p := p) J} (he : ImpliedError A J R basis τ e)
    (he' : ImpliedError A J R basis τ e') : e = e' := by
  obtain ⟨x, hx, hx'⟩ := he
  obtain ⟨y, hy, hy'⟩ := he'
  have hk : overQ (E' A J R basis) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hx, hy, sub_self]
  have hz : overQ (M A J - T₀ A J R) *ᵥ (x - y) = 0 := by
    ext i
    apply span_zero _ (hb.2 i)
    rintro _ ⟨j, rfl⟩
    exact congrFun hk j
  rw [mulVec_sub, hx', hy', sub_eq_zero] at hz
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun hz i)

private theorem correctPairs_aux_read (x : Vec ℤ (Jᶜ.card + p)) :
    readTrial J x = x ∘ (trialOrder J).symm := by
  ext (a|a) <;> rfl

private theorem correctPairs_aux_onto (y : Y (p := p) J) :
    ∃ x, readTrial J x = y := by
  refine ⟨y ∘ trialOrder J, ?_⟩
  rw [correctPairs_aux_read]
  ext i
  simp

/-- Extending by zero and numbering the two blocks preserves both label and cost. -/
private theorem correctPairs_aux_eval {G : Type} [AddCommGroup G]
    (v : ↥(Jᶜ) → G) (x : Vec ℤ (Jᶜ.card + p)) :
    evaluate (Sum.elim v (fun _ : Fin p ↦ (0 : G)) ∘ trialOrder J) x =
      ∑ i, decode J (readTrial J x) i • v i := by
  let w := Sum.elim v (fun _ : Fin p ↦ (0 : G))
  calc
    _ = ∑ i, readTrial J x i • w i := by
      apply Fintype.sum_equiv (trialOrder J)
      intro i
      simp [correctPairs_aux_read, w]
    _ = _ := by simp [Fintype.sum_sum_type, w, Deleted.decode]

private theorem correctPairs_aux_cost (x : Vec ℤ (Jᶜ.card + p)) :
    evaluate (extendedCost J B).val x = cost J B (decode J (readTrial J x)) := by
  have eq : (extendedCost J B).val =
      Sum.elim (fun i : ↥(Jᶜ) ↦ B.c.val i) (fun _ : Fin p ↦ (0 : ℚ)) ∘ trialOrder J := by
    ext j
    simp only [extendedCost, Fractions.val, Function.comp_apply]
    cases trialOrder (p := p) J j
    · rfl
    · simp
  rw [eq]
  exact correctPairs_aux_eval _ _

private theorem correctPairs_aux_original (x : Vec ℤ (Jᶜ.card + p)) :
    Trial.Original (shiftedInstance A J R B z e) (trialRows A J R basis τ) x ↔
      TrialPoint A J R basis B z τ e (readTrial J x) := by
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let lo := Sum.elim (fun i : ↥(Jᶜ) ↦ B.l i) (B.a - shift) - e
  let hi := Sum.elim (fun i : ↥(Jᶜ) ↦ B.u i) (B.b - shift) - e
  let σ := trialOrder (p := p) J
  let y := readTrial J x
  have hxy (i) : y (σ i) = x i := by
    simp [y, σ, correctPairs_aux_read]
  have box : Within (some ∘ (lo ∘ σ)) (some ∘ (hi ∘ σ)) x ↔ lo ≤ y ∧ y ≤ hi := by
    simp only [Within, Function.comp_apply, Option.some.injEq, forall_eq']
    change _ ↔ (∀ i, lo i ≤ y i) ∧ ∀ i, y i ≤ hi i
    rw [σ.surjective.forall (p := fun i ↦ lo i ≤ y i),
      σ.surjective.forall (p := fun i ↦ y i ≤ hi i)]
    simp only [hxy]
  have init : (initial A J R).submatrix id σ *ᵥ x = initial A J R *ᵥ y := by
    rw [submatrix_mulVec_equiv]
    simp [y, correctPairs_aux_read, σ]
  have rows : (∀ i, ((trialRows A J R basis τ i).den : ℤ) *
      ((trialRows A J R basis τ i).w ⬝ᵥ x) = (trialRows A J R basis τ i).num) ↔
      E' A J R basis *ᵥ decode J y = τ := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    have val := correctPairs_aux_eval ((E' A J R basis) i) x
    simpa [trialRows, evaluate, zsmul_eq_mul, dotProduct, mulVec, mul_comm, y, σ] using
      (show evaluate (Sum.elim ((E' A J R basis) i) (fun _ : Fin p ↦ (0 : ℤ)) ∘ σ) x = τ i ↔
        (∑ j, decode J y j • E' A J R basis i j) = τ i from
          by rw [val])
  change (((initial A J R).submatrix id σ *ᵥ x = 0 ∧
      Within (some ∘ (lo ∘ σ)) (some ∘ (hi ∘ σ)) x) ∧
      evaluate (extendedLabelling J B z).γ x = (extendedLabelling J B z).r) ∧ _ ↔ _
  have lab : evaluate (extendedLabelling J B z).γ x =
      ∑ i, decode J y i • B.L.γ i := correctPairs_aux_eval _ _
  rw [init, box, lab]
  erw [rows]
  change (((_ ∧ _ ∧ _) ∧ _) ∧ _) ↔ lo ≤ y ∧ y ≤ hi ∧ initial A J R *ᵥ y = 0 ∧
    E' A J R basis *ᵥ decode J y = τ ∧ (∑ i, decode J y i • B.L.γ i) =
      (extendedLabelling J B z).r
  tauto

/-- Transfer the verifier's guarantee, including failure, through the coordinate bijection. -/
private theorem correctPairs_aux_answer {q : Trial.Program} {d b D W : ℕ}
    {ans : Option (Vec ℤ (Jᶜ.card + p))}
    (hr : Trial.Run q d b (shiftedInstance A J R B z e) (trialRows A J R basis τ) D W ans) :
    TrialGuarantee (TrialBounds A J R basis D) (TrialPoint A J R basis B z τ e)
      (cost J B ∘ decode J) (ans.map (readTrial J)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := hr
  have hg := hs.2.2.2
  cases ans with
  | none =>
    rintro hb ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := correctPairs_aux_onto y
    exact hg (correctPairs_aux_prefix hb τ) ⟨x, (correctPairs_aux_original x).mpr hy⟩
  | some x =>
    refine ⟨(correctPairs_aux_original x).mp hg.1, ?_⟩
    intro hb y hy
    obtain ⟨v, rfl⟩ := correctPairs_aux_onto y
    have hle := hg.2 (correctPairs_aux_prefix hb τ) v ((correctPairs_aux_original v).mpr hy)
    change evaluate (extendedCost J B).val x ≤ evaluate (extendedCost J B).val v at hle
    rw [correctPairs_aux_cost, correctPairs_aux_cost] at hle
    exact hle

private theorem correctPairs_aux_execute {q : Trial.Program} {d b D W : ℕ}
    (hb : ErrorBasis A J R basis)
    (run : ∀ τ e, ∃ ans, Trial.Run q d b (shiftedInstance A J R B z e)
      (trialRows A J R basis τ) D (B.widthIndex W) ans) :
    ∃ trial, ExecutedTrials A J R basis q d b D W B z trial ∧
      Trials A J R basis D B z trial := by
  choose ans ha using run
  let trial := fun τ ↦ if he : ∃ e, ImpliedError A J R basis τ e then
      (ans τ he.choose).map (readTrial J) else none
  have exec : ExecutedTrials A J R basis q d b D W B z trial := by
    intro τ _
    refine ⟨fun hn ↦ dite_eq_right hn, fun e he ↦ ⟨_, ha τ e, ?_⟩⟩
    have hx : ∃ e, ImpliedError A J R basis τ e := ⟨e, he⟩
    rw [show trial τ = _ from dite_eq_left hx, correctPairs_aux_unique hb hx.choose_spec he]
  refine ⟨trial, exec, ?_⟩
  intro τ hen
  obtain ⟨miss, hit⟩ := exec τ hen
  refine ⟨miss, fun e he ↦ ?_⟩
  obtain ⟨v, hv, eq⟩ := hit e he
  rw [eq]
  exact correctPairs_aux_answer hv

end

/-- Claim 15.C (Correct pairs). In Proposition 15.2 assume the entry bound Φ, rank
bounds h on the deleted columns and k on the restricted deleted rows, and minor
bound ω for each restored row. Step (a) keeps a correct pair. For every correct pair
and error basis, |e′v| ≤ ω on circuit directions. On a kept pair, run the guarded trials
of Lemma G.1 in polynomial time in the dimensions and width index, with polynomial
register sizes. On a correct pair they optimize every feasible shift and all fail
on an infeasible shift. On any kept pair each returned point is feasible. -/
theorem correctPairs :
    ∀ k ω : ℕ, 0 < k → 0 < ω →
    ∃ q : Trial.Program, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d b : ℕ,
    ∀ (p n : ℕ) (A : Mat ℤ p n) (h Φ : ℕ), 0 < h → ω ≤ Φ →
      (∀ i j, (A i j).natAbs ≤ Φ) → (∃ J R, CorrectPair A h k ω J R) →
      -- (a) At least one pair kept by the TU test is correct.
      (∃ J R, RetainedPair A h k J R ∧ CorrectPair A h k ω J R) ∧
      -- (c) For every correct pair, each row of E′ satisfies |e′v| ≤ ω on circuits of T₀.
      (∀ J R, CorrectPair A h k ω J R → ErrorRowBound A ω J R) ∧
      -- (d) For every kept pair, trials return only feasible points. On a correct pair
      -- the cheapest point solves each feasible shift and all trials fail otherwise.
      (∀ J R, RetainedPair A h k J R →
        StepDTrials q G d b A h k ω J R (K k ω) (D' p h k ω Φ)) := by
  intro k ω hk ho
  have hK : 1 ≤ K k ω := Nat.mul_pos (Nat.factorial_pos k) (pow_pos ho _)
  obtain ⟨q, hq⟩ := tryingUnverifiedEquations k (K k ω) hK
  refine ⟨q, ?_⟩
  intro G add fin
  obtain ⟨d, b, run⟩ := hq G
  refine ⟨d, b, ?_⟩
  intro p n A h Φ hh hΦ ha hp
  obtain ⟨kept, bound, spec⟩ := correctPairsOfGuarantee A h k ω Φ hh hk ho hΦ ha hp
  refine ⟨kept, bound, ?_⟩
  intro J R hr r basis hb B z iso hw hz
  have tu := (correctPairs_aux_initial hr).submatrix id (trialOrder J)
  have size := correctPairs_aux_size hr hb
  obtain ⟨trial, exec, ht⟩ := correctPairs_aux_execute (B := B) (z := z) hb
    (fun τ e ↦ run (shiftedInstance A J R B z e) (B.widthIndex (D' p h k ω Φ)) r
      (trialRows A J R basis τ) iso tu size (fun i ↦
        ⟨_, _, rfl, rfl, correctPairs_aux_width (A := A) hw z e i⟩))
  obtain ⟨opt, safe⟩ := spec J R hr r basis hb B z trial hw hz ht
  exact ⟨trial, exec, safe, opt⟩

/-- Lemma 15.3 (Minors after adjoining a row). For nonzero integral u and integral v,
every minor of T + auvᵀ is affine in a, of the form σ + aξ. For |s| ≤ 1 and positive
bounds ω, ω′, the inequalities |σ| ≤ ω and |sσ − ξ| ≤ ω′ for every minor bound all
square minors of T with vᵀ adjoined by 2ωω′ in magnitude. -/
theorem minorsAfterAdjoiningRow :
    ∀ (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (s : ℤ) (ω ω' : ℕ), u ≠ 0 →
      |s| ≤ 1 → 1 ≤ ω → 1 ≤ ω' →
      let minor := fun (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n) (a : ℤ) ↦
        ((T + a • vecMulVec u v).submatrix I J).det
      (∀ k I J, ∃ σ ξ, ∀ a, minor k I J a = σ + a*ξ) ∧
      ((∀ k I J, ∃ σ ξ, (∀ a, minor k I J a = σ + a*ξ) ∧
        σ.natAbs ≤ ω ∧ (s*σ-ξ).natAbs ≤ ω') →
        AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) (2*ω*ω')) := by
  intro T u v s B C hu hs _ hc minor
  have linear (k) (I : Fin k → Fin p) (J : Fin k → Fin n) (a : ℤ) :
      minor k I J a = (T.submatrix I J).det +
        a * Affine.slope (T.submatrix I J) (vecMulVec (u ∘ I) (v ∘ J)) :=
    Affine.det_outer (T.submatrix I J) (u ∘ I) (v ∘ J) a
  refine ⟨fun k I J ↦ ⟨_, _, linear k I J⟩, fun h ↦ ?_⟩
  apply Affine.two_rows (T := T) (v := v) _ hu hs hc
  constructor
  · intro k I J
    obtain ⟨σ, ξ, he, hb, _⟩ := h k I J
    have h0 := (linear k I J 0).symm.trans (he 0)
    simp only [zero_mul, add_zero] at h0
    exact h0.symm ▸ hb
  · intro k I J
    obtain ⟨σ, ξ, he, _, hb⟩ := h k I J
    have h0 := (linear k I J 0).symm.trans (he 0)
    have h1 := (linear k I J 1).symm.trans (he 1)
    simp only [zero_mul, add_zero] at h0
    rw [h0, one_mul, one_mul] at h1
    rw [h0, add_left_cancel h1, ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hb

end GroupOptimization.GroupConstrainedIP
