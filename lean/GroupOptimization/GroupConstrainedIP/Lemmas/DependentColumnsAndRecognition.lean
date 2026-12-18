import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignUnit
import Challenges.GroupConstrainedIP.Lemmas.RowData
import Challenges.GroupConstrainedIP.MinorHeight

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma H.1. The factorization reply gives the rank s and both integral factors.
The matrix F is determined by A and P. -/
def factorOutput {n s : ℕ} (P : Mat ℤ n s) (Q : Mat ℤ s n) : Value :=
  .pair (.idx s) (.pair (.integerMatrix P) (.integerMatrix Q))

/-- Lemma H.1. The original row-interval problem followed by the supplied factors. -/
def factorInput {p n s : ℕ} (L : Labelling.{0} n) (c : Fractions n) (A : Mat ℤ p n)
    (l u : Vec (Option ℤ) p) (P : Mat ℤ n s) (Q : Mat ℤ s n) : Value :=
  .pair (rowInput L c A l u) (.pair (.integerMatrix P) (.integerMatrix Q))

/-- Lemma H.1. Save the recovery data alongside the reduced problem over the quotient. -/
def reducedOutput {p s : ℕ} (memory : Value) (H : Labelling.{0} s) (w : Fractions s)
    (F : Mat ℤ p s) (l u : Vec (Option ℤ) p) : Value :=
  .pair memory (rowInput H w F l u)

/-- Lemma H.1. Recovery receives the original data, saved memory and reduced answer. -/
def recoveryInput {s : ℕ} (input memory : Value) (ans : Answer s) : Value :=
  .pair input (.pair memory (.ipAnswer ans))

/-- Lemma H.1. Mod out precisely by the labels of (I − PQ)ℤⁿ. The reduced coordinates
have the labels of the columns of P modulo this subgroup, with the projected target. -/
def QuotientLabels {n s : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} s)
    (P : Mat ℤ n s) (Q : Mat ℤ s n) :=
  ∃ π : L.G →+ H.G, Function.Surjective π ∧
    (∀ g, π g = 0 ↔ ∃ z : Vec ℤ n, evaluate L.γ ((1 - P*Q) *ᵥ z) = g) ∧
    H.r = π L.r ∧ ∀ j, H.γ j = π (evaluate L.γ (P.col j))

/-- Lemma H.1. The reduced feasible set is exactly the image of the original one. -/
def FeasibleImage {p n s : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} s)
    (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n) (l u : Vec (Option ℤ) p) :=
  ∀ y, (Within l u ((A*P) *ᵥ y) ∧ evaluate H.γ y = H.r) ↔
    ∃ x, Within l u (A *ᵥ x) ∧ evaluate L.γ x = L.r ∧ Q *ᵥ x = y

/-- Lemma H.1. If the cost factors through Q, keep cᵀP. Otherwise use zero and
save an improving, label-preserving integral direction in the kernel of Q. -/
def LinealityCost {n s : ℕ} (L : Labelling.{0} n) (c : Fractions n)
    (P : Mat ℤ n s) (Q : Mat ℤ s n) (w : Fractions s) (ray : Option (Vec ℤ n)) :=
  let factors := ∀ z, evaluate c.val ((1 - P*Q) *ᵥ z) = 0
  match ray with
  | none => factors ∧ ∀ j, w.val j = evaluate c.val (P.col j)
  | some r => ¬factors ∧ w.val = 0 ∧ Q *ᵥ r = 0 ∧ evaluate L.γ r = 0 ∧ evaluate c.val r < 0

/-- Lemma H.1. Recovery lifts the supplied point and, when the cost factors, the
supplied direction. With zero working cost it returns the saved kernel direction. -/
def LiftsThrough {n s : ℕ} (Q : Mat ℤ s n) (ray : Option (Vec ℤ n)) :
    Answer s → Answer n → Prop
  | .infeasible, .infeasible => True
  | .optimal y, .optimal x => ray = none ∧ Q *ᵥ x = y
  | .optimal y, .unbounded x r => ray = some r ∧ Q *ᵥ x = y
  | .unbounded y v, .unbounded x r => ray = none ∧ Q *ᵥ x = y ∧ Q *ᵥ r = v
  | _, _ => False

/-- Lemma H.1. Output both the reduced problem and recovery data. A false flag
means the cost factors. The other flag accompanies the actual kernel direction. -/
def LinealityReduction {p n s : ℕ} (L : Labelling.{0} n) (c : Fractions n)
    (A : Mat ℤ p n) (l u : Vec (Option ℤ) p) (P : Mat ℤ n s) (Q : Mat ℤ s n)
    (post : ICode) (d e : ℕ) (out : Value) :=
  ∃ (H : Labelling.{0} s) (w : Fractions s) (ray : Option (Vec ℤ n)) (saved : Value),
    QuotientLabels L H P Q ∧ FeasibleImage L H A P Q l u ∧ LinealityCost L c P Q w ray ∧
    let memory := Value.pair saved (match ray with
      | none => .bit false
      | some r => .pair (.bit true) (.integerVector r))
    out = reducedOutput memory H w (A*P) l u ∧
    ∀ ans, RowAnswer H w (A*P) l u ans →
      let data := recoveryInput (factorInput L c A l u P Q) memory ans
      Solves post d e data.words data fun result ↦
        RowAnswer L c A l u result ∧ LiftsThrough Q ray ans result

open Certificates

/-! The selected rows have the same kernel as the full matrix. -/

section
variable {p n r : ℕ} (A : Mat ℤ p n)

private abbrev removingLineality_aux_rows := Greedy.order (overQ A) ∅ rfl

private def removingLineality_aux_D := A.submatrix (removingLineality_aux_rows A) id

private theorem removingLineality_aux_rank :
    (overQ (removingLineality_aux_D A))ᵀ.rank = (overQ A).rank := by
  have h : LinearIndependent ℚ (overQ (removingLineality_aux_D A)).row :=
    (Greedy.order_spec (overQ A) ∅ rfl).2
  rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card h, Fintype.card_fin]

private abbrev removingLineality_aux_cols :=
  Greedy.order (overQ (removingLineality_aux_D A))ᵀ ∅ (removingLineality_aux_rank A)

private theorem removingLineality_aux_nonsingular :
    (A.submatrix (removingLineality_aux_rows A) (removingLineality_aux_cols A)).det ≠ 0 := by
  let B := A.submatrix (removingLineality_aux_rows A) (removingLineality_aux_cols A)
  have hl : LinearIndependent ℚ (overQ B)ᵀ.row :=
    (Greedy.order_spec (overQ (removingLineality_aux_D A))ᵀ ∅ (removingLineality_aux_rank A)).2
  have hd := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl))
  change (overQ B)ᵀ.det ≠ 0 at hd
  rw [det_transpose, ← Lattice.Inverse.detCast] at hd
  exact Int.cast_ne_zero.mp hd

private theorem removingLineality_aux_extend (P : Mat ℤ n (overQ A).rank) (Q : Mat ℤ (overQ A).rank n)
    (h : removingLineality_aux_D A * P * Q = removingLineality_aux_D A) : A * P * Q = A := by
  let R := P * Q - 1
  have hd : removingLineality_aux_D A * R = 0 := by
    rw [show R = P * Q - 1 from rfl, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hz : A * R = 0 := by
    ext i j
    have hv : removingLineality_aux_D A *ᵥ R.col j = 0 := funext fun k ↦ congrFun (congrFun hd k) j
    have he : Resign.reduced (overQ A) *ᵥ intVec ℚ (R.col j) = 0 := by
      refine (cast_mulVec (removingLineality_aux_D A) (R.col j)).symm.trans ?_
      rw [hv]
      simp
    have hh := (Resign.reduced_eq (overQ A) _).mp he
    rw [overQ, ← cast_mulVec] at hh
    exact Int.cast_eq_zero.mp (show ((A *ᵥ R.col j) i : ℚ) = 0 from congrFun hh i)
  rwa [show R = P * Q - 1 from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    sub_eq_zero] at hz

/-- A section whose restriction to the selected rows is nonsingular. -/
private structure removingLineality_aux_Frame (D : Mat ℤ r n) where
  P : Mat ℤ n r
  inv : Lattice.Inverse (D * P)

private def removingLineality_aux_initial : removingLineality_aux_Frame (removingLineality_aux_D A) :=
  ⟨(1 : Mat ℤ n n).submatrix id (removingLineality_aux_cols A), Lattice.Inverse.ofDet (by
    erw [mul_submatrix_one (Equiv.refl _) (removingLineality_aux_cols A) (removingLineality_aux_D A)]
    exact removingLineality_aux_nonsingular A)⟩

variable {D : Mat ℤ r n} (F : removingLineality_aux_Frame D)

private def removingLineality_aux_Z := F.inv.num * D
private def removingLineality_aux_Q : Mat ℤ r n :=
  Matrix.of fun i j ↦ removingLineality_aux_Z F i j / (F.inv.den : ℤ)
private def removingLineality_aux_rem (i : Fin r) (j : Fin n) := removingLineality_aux_Z F i j % (F.inv.den : ℤ)
private abbrev removingLineality_aux_more := ∃ i j, removingLineality_aux_rem F i j ≠ 0

private theorem removingLineality_aux_pos : (0 : ℤ) < F.inv.den := by exact_mod_cast F.inv.pos

private theorem removingLineality_aux_inverse : F.inv.num * (D * F.P) = (F.inv.den : ℤ) • (1 : Mat ℤ r r) := by
  rw [F.inv.num_eq, F.inv.den_eq, Lattice.numerator_mul]

private def removingLineality_aux_new (j : Fin n) := Pi.single j 1 - F.P *ᵥ (removingLineality_aux_Q F).col j
private def removingLineality_aux_replace (i : Fin r) (j : Fin n) :=
  F.P.updateCol i (removingLineality_aux_new F j)

private theorem removingLineality_aux_residual (i : Fin r) (j : Fin n) :
    (F.inv.num *ᵥ D *ᵥ removingLineality_aux_new F j) i = removingLineality_aux_rem F i j := by
  rw [removingLineality_aux_new, mulVec_sub, mulVec_single_one, mulVec_mulVec, mulVec_sub,
    mulVec_mulVec, removingLineality_aux_inverse, smul_mulVec, one_mulVec,
    removingLineality_aux_rem, Int.emod_def]
  rfl

/-- Cramer’s rule identifies the signed determinant after a pivot with the
positive remainder of the chosen entry. -/
private theorem removingLineality_aux_descent {i : Fin r} {j : Fin n} (h : removingLineality_aux_rem F i j ≠ 0) :
    (D * removingLineality_aux_replace F i j).det ≠ 0 ∧
      (D * removingLineality_aux_replace F i j).det.natAbs < F.inv.den := by
  have he : (D * F.P).det.sign * (D * removingLineality_aux_replace F i j).det =
      removingLineality_aux_rem F i j := by
    rw [← removingLineality_aux_residual, removingLineality_aux_replace, mul_updateCol,
      ← cramer_apply, cramer_eq_adjugate_mulVec,
      F.inv.num_eq, Lattice.numerator, smul_mulVec]
    rfl
  have hx := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_sign, ite_eq_right F.inv.det_ne, one_mul] at hx
  have hp : 0 ≤ removingLineality_aux_rem F i j := Int.emod_nonneg _ (removingLineality_aux_pos F).ne'
  have hs : removingLineality_aux_rem F i j < F.inv.den := Int.emod_lt_of_pos _ (removingLineality_aux_pos F)
  omega

private def removingLineality_aux_improve (h : removingLineality_aux_more F) : removingLineality_aux_Frame D :=
  ⟨removingLineality_aux_replace F (Machine.pick h) (Machine.pick (pick_spec h)),
    Lattice.Inverse.ofDet (removingLineality_aux_descent F (pick_spec (pick_spec h))).1⟩

private def removingLineality_aux_step :=
  if h : removingLineality_aux_more F then removingLineality_aux_improve F h else F

private def removingLineality_aux_run : ℕ → removingLineality_aux_Frame D
  | 0 => F
  | k+1 => removingLineality_aux_step (removingLineality_aux_run k)

private theorem removingLineality_aux_stops (k : ℕ) (hd : F.inv.den ≤ k) :
    ¬ removingLineality_aux_more (removingLineality_aux_run F k) := by
  suffices ∀ j, removingLineality_aux_more (removingLineality_aux_run F j) →
      (removingLineality_aux_run F j).inv.den + j ≤ F.inv.den by
    intro hm
    have := this k hm
    have := (removingLineality_aux_run F k).inv.pos
    omega
  intro j
  induction j with
  | zero => exact fun _ ↦ le_rfl
  | succ j ih =>
    intro h
    rw [removingLineality_aux_run, removingLineality_aux_step] at h ⊢
    split at h <;> rename_i hm
    · rw [dite_eq_left hm]
      have hs : (removingLineality_aux_improve (removingLineality_aux_run F j) hm).inv.den <
          (removingLineality_aux_run F j).inv.den :=
        (removingLineality_aux_descent _ (pick_spec (pick_spec hm))).2
      specialize ih hm
      omega
    · exact (hm h).elim

private theorem removingLineality_aux_exact (h : ¬ removingLineality_aux_more F) :
    removingLineality_aux_Q F * F.P = 1 ∧ D * F.P * removingLineality_aux_Q F = D := by
  have he : removingLineality_aux_Z F = (F.inv.den : ℤ) • removingLineality_aux_Q F := by
    ext i j
    have hr : removingLineality_aux_rem F i j = 0 := by_contra fun h' ↦ h ⟨i,j,h'⟩
    rw [removingLineality_aux_rem, Int.emod_def, sub_eq_zero] at hr
    exact hr
  have cancel {s : ℕ} {X Y : Mat ℤ r s}
      (h : (F.inv.den : ℤ) • X = (F.inv.den : ℤ) • Y) : X = Y :=
    Matrix.ext fun i j ↦ mul_left_cancel₀ (removingLineality_aux_pos F).ne' (congrFun (congrFun h i) j)
  constructor
  · apply cancel
    rw [← Matrix.smul_mul, ← he, removingLineality_aux_Z, Matrix.mul_assoc, removingLineality_aux_inverse]
  have hi : D * F.P * F.inv.num = (F.inv.den : ℤ) • (1 : Mat ℤ r r) := by
    rw [F.inv.num_eq, F.inv.den_eq, Lattice.numerator, Matrix.mul_smul, mul_adjugate,
      smul_smul, Int.sign_mul_self]
  apply cancel
  rw [← Matrix.mul_smul, ← he, removingLineality_aux_Z, ← Matrix.mul_assoc, hi, Matrix.smul_mul, Matrix.one_mul]

end

section
variable {p n s Δ : ℕ} {A : Mat ℤ p n} {P : Mat ℤ n s} {Q : Mat ℤ s n}

private theorem removingLineality_aux_range {K : Type} [Field K] (φ : ℤ →+* K)
    (h : A * P * Q = A) :
    LinearMap.range ((A * P).map φ).mulVecLin = LinearMap.range (A.map φ).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨P.map φ *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.map_mul]⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨Q.map φ *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      ← Matrix.map_mul, h]⟩

private theorem removingLineality_aux_matroid (h : A * P * Q = A) (X : Set (Fin p)) :
    LinearIndepOn ℚ (overQ (A * P)).row X ↔ LinearIndepOn ℚ (overQ A).row X := by
  constructor
  · intro he
    apply LinearIndepOn.of_comp (overQ P).vecMulLinear
    rw [overQ, Matrix.map_mul] at he
    exact he
  · intro he
    apply LinearIndepOn.of_comp (overQ Q).vecMulLinear
    change LinearIndepOn ℚ (overQ (A * P) * overQ Q).row X
    rwa [overQ, overQ, ← Matrix.map_mul, h]

/-- Restricting to the initial columns exhibits every full minor as a divisor
of the corresponding original minor, up to column permutation. -/
private theorem removingLineality_aux_minors (h : A * P * Q = A)
    (ha : RankMinors A Δ) (hs : (overQ A).rank = s) : RankMinors (A * P) Δ := by
  subst s
  let J := removingLineality_aux_cols A
  have hf (I : Fin (overQ A).rank → Fin p) :
      (A.submatrix I J).det = ((A * P).submatrix I id).det * (Q.submatrix id J).det := by
    rw [← det_mul, ← submatrix_mul (A * P) Q I id J Function.bijective_id, h]
  have hn : (Q.submatrix id J).det ≠ 0 :=
    (mul_ne_zero_iff.mp ((hf (removingLineality_aux_rows A)) ▸
      (show (A.submatrix (removingLineality_aux_rows A) J).det ≠ 0 from removingLineality_aux_nonsingular A))).2
  intro r hr
  have eq : r = (overQ A).rank := hr.trans (congrArg (fun U : Submodule ℚ (Fin p → ℚ) ↦ Module.finrank ℚ U)
    (removingLineality_aux_range (Int.castRingHom ℚ) h))
  clear hr
  subst r
  intro I K
  by_cases hk : Function.Injective K
  · let e := Equiv.ofBijective K (Finite.injective_iff_bijective.mp hk)
    have he : |((A * P).submatrix I K).det| = |((A * P).submatrix I id).det| :=
      abs_det_submatrix_equiv_equiv (Equiv.refl _) e ((A * P).submatrix I id)
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_inj] at he
    rw [he]
    refine le_trans ?_ (ha _ rfl I J)
    rw [hf, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hk
  rw [det_zero_of_column_eq hne (fun k ↦ by simp [he]), Int.natAbs_zero]
  exact Nat.zero_le _

private def removingLineality_aux_final (A : Mat ℤ p n) (Δ : ℕ) :=
  removingLineality_aux_run (removingLineality_aux_initial A) Δ

private def removingLineality_aux_out (A : Mat ℤ p n) (Δ : ℕ) :=
  factorOutput (removingLineality_aux_final A Δ).P (removingLineality_aux_Q (removingLineality_aux_final A Δ))

private theorem removingLineality_aux_factors (ha : RankMinors A Δ) :
    let s := (overQ A).rank
    ∃ (P : Mat ℤ n s) (Q : Mat ℤ s n),
      let F := A * P
      removingLineality_aux_out A Δ = factorOutput P Q ∧
      Q * P = 1 ∧ A = F * Q ∧ RankMinors F Δ ∧ (overQ F).rank = s ∧
      Circuits.columns F = Circuits.columns A ∧
      ∀ S, LinearIndepOn ℚ (overQ F).row S ↔ LinearIndepOn ℚ (overQ A).row S := by
  have hd : (removingLineality_aux_initial A).inv.den ≤ Δ := by
    rw [(removingLineality_aux_initial A).inv.den_eq]
    change (removingLineality_aux_D A * (1 : Mat ℤ n n).submatrix id
      (removingLineality_aux_cols A)).det.natAbs ≤ Δ
    erw [mul_submatrix_one (Equiv.refl _) (removingLineality_aux_cols A) (removingLineality_aux_D A)]
    exact ha _ rfl (removingLineality_aux_rows A) (removingLineality_aux_cols A)
  obtain ⟨hp,hq⟩ := removingLineality_aux_exact (removingLineality_aux_final A Δ)
    (removingLineality_aux_stops _ Δ hd)
  have h := removingLineality_aux_extend A _ _ hq
  exact ⟨_,_,rfl,hp,h.symm,removingLineality_aux_minors h ha rfl,
    congrArg (fun U : Submodule ℚ (Fin p → ℚ) ↦ Module.finrank ℚ U)
      (removingLineality_aux_range (Int.castRingHom ℚ) h),
    removingLineality_aux_range (Int.castRingHom ℝ) h,removingLineality_aux_matroid h⟩

end

/-! The integer programs keep the positive divisor in a rational register. -/

section

variable {Ω : Type*} {E : Env Ω} {p n r : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Mat ℤ (n u) (r u)} {D : ∀ u, Mat ℤ (r u) (n u)}
    {F : ∀ u, removingLineality_aux_Frame (D u)}

private theorem removingLineality_aux_mul (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerMatrix (B u))) (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ .integerMatrix (A u * B u)) := by
  have a : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have b : SP E (fun u ↦ .mat (overQ (B u))) := hb
  exact (a.matrixMul b hr).congr fun u ↦ congrArg Value.mat Matrix.map_mul.symm

private theorem removingLineality_aux_col {j : ∀ u, Fin (n u)} (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .heights ((A u).col (j u))) := by
  have h : SP E (fun u ↦ .mat (overQ (A u))) := ha
  exact h.matrixColumn hj

private theorem removingLineality_aux_division (hd : SP E (fun u ↦ .integerMatrix (D u)))
    (hp : SP E (fun u ↦ .integerMatrix (F u).P)) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .pair (.integerMatrix (removingLineality_aux_Q (F u)))
      (.integerMatrix (Matrix.of (removingLineality_aux_rem (F u))))) := by
  have hb : SP E (fun u ↦ .mat (overQ (D u * (F u).P))) := removingLineality_aux_mul hd hp hd.len
  have hi := hb.integerInverse fun u ↦ (F u).inv
  have hz : SP E (fun u ↦ .integerMatrix (removingLineality_aux_Z (F u))) :=
    removingLineality_aux_mul (A := fun u ↦ (F u).inv.num) hi.snd hd hp.len
  have hv : ISP E (fun u ↦ .vec (r u) fun i ↦ .pair (.heights (removingLineality_aux_Q (F u) i))
      (.heights (removingLineality_aux_rem (F u) i))) := by
    refine (hd.len.integer hs).vec fun U l hi' ↦ ?_
    have hx : SP U (fun i ↦ .heights (removingLineality_aux_Z (F i.1) i.2)) :=
      (hz.pull l).get (i := fun i ↦ i.2) hi'
    have hden : SP U (fun i ↦ .heights fun _ : Fin (n i.1) ↦ ((F i.1).inv.den : ℤ)) := by
      refine hx.len.vector fun _ t _ ↦ ?_
      exact (hi.fst.pull (t.trans l)).congr fun _ ↦ by simp
    exact hx.divArrayPass hden (l.silent hs) fun i _ ↦ removingLineality_aux_pos _
  refine hv.share hs fun U l h ↦ ?_
  have hq := h.len.vec (x := fun u i ↦ .heights (removingLineality_aux_Q (F u) i)) fun _ t hi ↦
    ((h.pull t).get (i := fun i ↦ i.2) hi).fst
  have hr := h.len.vec (x := fun u i ↦ .heights (removingLineality_aux_rem (F u) i)) fun _ t hi ↦
    ((h.pull t).get (i := fun i ↦ i.2) hi).snd
  exact (hq.both hr).integer (l.silent hs)

private theorem removingLineality_aux_nonzero {x : ∀ u, Vec ℤ (n u)} (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ .bit (decide (∃ j, x u j ≠ 0))) := by
  refine hx.len.any fun U l hj ↦ ?_
  exact (((hx.pull l).entry hj).eqQ (Run.zeroQ U)).neg.iff fun _ ↦ by simp

private theorem removingLineality_aux_rowRem
    (hr : SP E (fun u ↦ .integerMatrix (Matrix.of (removingLineality_aux_rem (F u)))))
    {i : ∀ u, Fin (r u)} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .heights (removingLineality_aux_rem (F u) (i u))) :=
  hr.get (i := i) hi

private theorem removingLineality_aux_improvement
    (hp : SP E (fun u ↦ .integerMatrix (F u).P))
    (hq : SP E (fun u ↦ .integerMatrix (removingLineality_aux_Q (F u))))
    (hr : SP E (fun u ↦ .integerMatrix (Matrix.of (removingLineality_aux_rem (F u)))))
    (h : ∀ u, removingLineality_aux_more (F u)) :
    SP E (fun u ↦ .integerMatrix (removingLineality_aux_improve (F u) (h u)).P) := by
  have hi := hr.len.selectIndex (R := fun u i ↦ ∃ j, removingLineality_aux_rem (F u) i j ≠ 0)
    h fun _ l hi ↦ (removingLineality_aux_nonzero (removingLineality_aux_rowRem (hr.pull l) hi)).congr
      fun _ ↦ Resign.Task.equalTests
  have hx : SP E (fun u ↦ .heights (removingLineality_aux_rem (F u) (Machine.pick (h u)))) :=
    removingLineality_aux_rowRem hr hi
  have hj := hx.len.selectIndex (fun u ↦ pick_spec (h u)) fun U l hj ↦
    (((hx.pull l).entry hj).eqQ (Run.zeroQ U)).neg.iff fun _ ↦ by simp
  have hv := (hp.len.singleHeight hj).subHeights (hp.matrixVecZ (removingLineality_aux_col hq hj))
  refine hp.len.vec fun _ l ha ↦ ?_
  have hy := (hv.pull l).entry ha
  have hm : SP E (fun u ↦ .mat (overQ (F u).P)) := hp
  have hx := (hm.pull l).line ha
  refine hx.len.vector fun _ t hb ↦ ?_
  have he := hb.eqFin (hi.pull (t.trans l))
  exact (he.iteQ (hy.pull t) ((hx.pull t).entry hb)).congr fun u ↦ by
    simp [removingLineality_aux_improve, removingLineality_aux_replace, overQ,
      Matrix.updateCol_apply, removingLineality_aux_new]

private theorem removingLineality_aux_stepProgram
    (hd : SP E (fun u ↦ .integerMatrix (D u))) (hp : SP E (fun u ↦ .integerMatrix (F u).P))
    (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .integerMatrix (removingLineality_aux_step (F u)).P) := by
  refine (removingLineality_aux_division hd hp hs).share hs fun U l h ↦ ?_
  have test : SP U (fun u ↦ .bit (decide (removingLineality_aux_more (F u)))) :=
    (h.snd.len.any (R := fun u i ↦ ∃ j, removingLineality_aux_rem (F u) i j ≠ 0) fun _ t hi ↦
      (removingLineality_aux_nonzero (removingLineality_aux_rowRem (h.snd.pull t) hi)).congr
        fun _ ↦ Resign.Task.equalTests).congr
        fun _ ↦ Resign.Task.equalTests
  apply Run.integer _ (l.silent hs)
  refine test.branchOn (Q := fun _ _ ↦ True) ?_ ?_
  · intro V t
    have a := removingLineality_aux_improvement (E := V)
      (D := fun i ↦ D i.1) (F := fun i ↦ F i.1) (hp.pull (t.trans l))
      (h.fst.pull t) (h.snd.pull t) (fun i ↦ i.2)
    exact a.congr fun i ↦ by
      rw [removingLineality_aux_step, dite_eq_left (show removingLineality_aux_more (F i.1) from i.2)]
  · intro V t
    exact (hp.pull (t.trans l)).congr fun i ↦ by
      rw [removingLineality_aux_step, dite_eq_right (show ¬ removingLineality_aux_more (F i.1) from i.2)]
      rfl

/-- Unroll the fixed budget. Once all divisions are exact a step leaves the section unchanged. -/
private theorem removingLineality_aux_loop (hd : SP E (fun u ↦ .integerMatrix (D u)))
    (hp : SP E (fun u ↦ .integerMatrix (F u).P)) (hs : ∀ u, E.oracle u = silent)
    (Δ : ℕ) : ISP E (fun u ↦ .integerMatrix (removingLineality_aux_run (F u) Δ).P) := by
  induction Δ with
  | zero => exact hp.integer hs
  | succ k ih =>
    exact ih.share hs fun _ l hx ↦
      removingLineality_aux_stepProgram (F := fun u ↦ removingLineality_aux_run (F u) k)
      (hd.pull l) hx (l.silent hs)

private theorem removingLineality_aux_program (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hs : ∀ u, E.oracle u = silent) (Δ : ℕ) :
    ISP E (fun u ↦ removingLineality_aux_out (A u) Δ) := by
  have m : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have hi := m.greedyOrder m.len.empty (fun _ ↦ rfl)
  have d : SP E (fun u ↦ .mat (overQ (removingLineality_aux_D (A u)))) := m.pickRows hi
  have t := d.transposed hn
  have hj := t.greedyOrder t.len.empty (fun u ↦ removingLineality_aux_rank (A u))
  have idZ : SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u)))) :=
    hn.identityMatrix.congr fun u ↦ by simp [overQ, Matrix.map_one]
  have hp : SP E (fun u ↦ .integerMatrix (removingLineality_aux_initial (A u)).P) := idZ.pickColumns hj
  have h := removingLineality_aux_loop (F := fun u ↦ removingLineality_aux_initial (A u)) d hp hs Δ
  refine h.share hs fun U l hx ↦ ?_
  have hs' := l.silent hs
  have v := removingLineality_aux_division (F := fun u ↦ removingLineality_aux_final (A u) Δ) (d.pull l) hx hs'
  refine v.share hs' fun V k hv ↦ ?_
  exact (hv.fst.len.both ((hx.pull k).both hv.fst)).integer (k.silent hs')

end

/-! If the whole matrix vanishes both factors have no entries. Otherwise
a nonzero entry supplies the rational unit for the determinant calculations. -/

private structure removingLineality_aux_Matrix where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n

private def removingLineality_aux_src (I : removingLineality_aux_Matrix) :=
  Value.pair (.idx I.n) (.integerMatrix I.A)
private def removingLineality_aux_size (I : removingLineality_aux_Matrix) := I.p + I.n
private def removingLineality_aux_present (I : removingLineality_aux_Matrix) := ∃ i j, I.A i j ≠ 0

private theorem removingLineality_aux_words :
    Time removingLineality_aux_size (fun I ↦ (removingLineality_aux_src I).words) := by
  have hp : Time removingLineality_aux_size (fun I ↦ I.p) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time removingLineality_aux_size (fun I ↦ I.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hm := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  refine (((hn.add (.const 1)).add hm).add (.const 1)).mono fun I ↦ ?_
  have ha : (Value.integerMatrix I.A).words = _ := Value.mat_words (overQ I.A)
  rw [removingLineality_aux_src, Value.words, Value.words, ha]

private abbrev removingLineality_aux_env :=
  make removingLineality_aux_size removingLineality_aux_src removingLineality_aux_words

section
variable {Ω : Type*} {E : Env Ω} {J : Ω → removingLineality_aux_Matrix}

private theorem removingLineality_aux_test (ha : Seed.SP E (fun u ↦ removingLineality_aux_src (J u))) :
    Seed.SP E (fun u ↦ .bit (decide (removingLineality_aux_present (J u)))) := by
  have mat := ha.snd
  have ok := mat.len.any (R := fun u i ↦ ∃ j, (J u).A i j ≠ 0) fun F l hi ↦ by
    have row := (mat.pull l).get (i := fun i ↦ i.2) hi
    refine (row.len.any (R := fun i j ↦ (J i.1).A i.2 j ≠ 0) ?_).congr fun _ ↦ Resign.Task.equalTests
    intro G r hj
    have v := (row.pull r).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  exact ok.congr fun _ ↦ Resign.Task.equalTests

private theorem removingLineality_aux_prepare (ha : Seed.SP E (fun u ↦ removingLineality_aux_src (J u)))
    (h : ∀ u, removingLineality_aux_present (J u)) :
    Seed.SP E (fun u ↦ .pair (Seed.seed true) (removingLineality_aux_src (J u))) := by
  have mat := ha.snd
  let R := fun u i ↦ ∃ j, (J u).A i j ≠ 0
  have rows : ∀ u, ∃ i, R u i := h
  have index := mat.len.selectIndex (R := R) rows fun F l hi ↦ by
    have row := (mat.pull l).get (i := fun i ↦ i.2) hi
    refine (row.len.any (R := fun i j ↦ (J i.1).A i.2 j ≠ 0) ?_).congr fun _ ↦ Resign.Task.equalTests
    intro G r hj
    have v := (row.pull r).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  let i := fun u ↦ Machine.pick (rows u)
  have row := mat.get (i := i) index
  have hs (u) : ∃ j, (J u).A (i u) j ≠ 0 := Machine.pick_spec (rows u)
  have col := row.len.selectIndex (R := fun u j ↦ (J u).A (i u) j ≠ 0) hs fun F l hj ↦ by
    have v := (row.pull l).get (i := fun i ↦ i.2) hj
    exact (v.eqQ (v.subQ v)).neg.iff fun _ ↦ by simp
  have v := row.get (i := fun u ↦ Machine.pick (hs u)) col
  have hn (u) : ((J u).A (i u) (Machine.pick (hs u)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (hs u))
  have one : Seed.SP E (fun _ ↦ .rat 1) := (v.divQ v hn).congr fun u ↦ by rw [div_self (hn u)]
  exact ((Seed.Run.one E).both one).both ha

end

private theorem removingLineality_aux_blank (I : removingLineality_aux_Matrix)
    (h : ¬ removingLineality_aux_present I) (Δ : ℕ) :
    removingLineality_aux_out I.A Δ = .pair (.idx 0)
      (.pair (.vec I.n fun _ ↦ .vec 0 fun _ ↦ .bit false) (.vec 0 fun _ ↦ .bit false)) := by
  have ha : I.A = 0 := Matrix.ext fun i j ↦ by_contra fun hh ↦ h ⟨i,j,hh⟩
  have hz : (overQ I.A).rank = 0 := by rw [ha, overQ, Matrix.map_zero, Matrix.rank_zero]; simp
  unfold removingLineality_aux_out factorOutput
  refine congrArg₂ Value.pair (congrArg Value.idx hz) (congrArg₂ Value.pair ?_ ?_)
  · exact Value.vec_eq rfl fun _ _ _ ↦ Value.vec_eq hz fun _ j _ ↦ Fin.elim0 j
  exact Value.vec_eq hz fun _ j _ ↦ Fin.elim0 j

private theorem removingLineality_aux_assembled (Δ : ℕ) :
    Act removingLineality_aux_env (fun I ↦ removingLineality_aux_out I.A Δ) := by
  have arg : Act removingLineality_aux_env removingLineality_aux_src := Act.arg removingLineality_aux_env rfl
  refine arg.fst.byZero ?_ ?_
  · let E := removingLineality_aux_env.on fun I ↦ I.n = 0
    have a : Act E (fun I ↦ removingLineality_aux_src I.val) := Act.arg E rfl
    have z := Resign.zeros a.fst
    have eq : (fun I : {I : removingLineality_aux_Matrix // I.n = 0} ↦ removingLineality_aux_out I.val.A Δ) =
        fun I ↦ Value.pair (.idx I.val.n) (.pair (.vec I.val.n fun _ ↦ .bit false)
          (.vec I.val.n fun _ ↦ .bit false)) := by
      funext I
      have he := I.property
      have hn : ¬ removingLineality_aux_present I.val := fun ⟨_,j,_⟩ ↦ by have := j.isLt; omega
      rw [removingLineality_aux_blank _ hn, he]
      congr 2
      exact Value.vec_eq rfl fun i _ _ ↦ Fin.elim0 i
    rw [eq]
    exact a.fst.pair (z.pair z)
  let E := removingLineality_aux_env.on (fun I ↦ ¬ I.n = 0)
  let C := fun I : {I : removingLineality_aux_Matrix // ¬ I.n = 0} ↦ removingLineality_aux_present I.val
  have a : Act E (fun I ↦ removingLineality_aux_src I.val) := Act.arg E rfl
  obtain ⟨_,v⟩ := Resign.zeros a.fst
  obtain ⟨_,same⟩ := a
  have pad := same.pair (v.pair same)
  have start := pad.comp (Seed.Integral.start (fun I ↦ Nat.pos_of_ne_zero I.property) pad.out)
  have unit := (start.comp start.out.first).pair same
  have seed : Seed.SP E (fun I ↦ removingLineality_aux_src I.val) := Seed.Run.arg _
  obtain ⟨_,check⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (removingLineality_aux_test seed)
  have pos : Seed.SP (E.on C) (fun I ↦ removingLineality_aux_src I.val.val) := Seed.Run.arg _
  obtain ⟨_,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl)
    (removingLineality_aux_prepare pos (fun I ↦ I.property))
  have m : SP (E.on C) (fun I ↦ removingLineality_aux_src I.val.val) := Run.arg _
  obtain ⟨_,solve⟩ := Seed.Integral.simulated (removingLineality_aux_program m.snd m.fst (fun _ ↦ rfl) Δ)
  let F := E.on (fun I ↦ ¬ C I)
  have blank : Seed.SP F (fun I ↦ removingLineality_aux_out I.val.val.A Δ) := by
    have l : Seed.SP F (fun I ↦ removingLineality_aux_src I.val.val) := Seed.Run.arg F
    have z := Seed.Run.zero F
    have nil := z.vec (x := fun _ _ ↦ .bit false) fun V _ _ ↦ Seed.Run.no V
    have tab := l.fst.vec (x := fun _ _ ↦ .vec 0 fun _ ↦ .bit false) fun _ t _ ↦ nil.pull t
    exact (z.both (tab.both nil)).congr fun I ↦ (removingLineality_aux_blank _ I.property Δ).symm
  obtain ⟨_,both⟩ := Seed.Integral.split (E := E) (C := C)
    (src := fun I ↦ .pair (Seed.seed false) (E.src I))
    (a := fun I : {I : removingLineality_aux_Matrix // ¬ I.n = 0} ↦ removingLineality_aux_out I.val.A Δ)
    check ⟨_,prep.comp solve⟩
      (Seed.Integral.discrete (fun _ ↦ rfl) blank)
  exact ⟨_,unit.comp both⟩

/-! Number the quotient by keeping one representative of each coset in the original table. -/

section
variable {n : ℕ} (L : Labelling.{0} n)

private abbrev removingLineality_aux_H := (labelHom L.γ).range
private abbrev removingLineality_aux_Group := L.G ⧸ removingLineality_aux_H L

private def removingLineality_aux_project : L.G →+ removingLineality_aux_Group L := QuotientAddGroup.mk' _

private def removingLineality_aux_same (x y : L.G) := (IP.preimage L.γ (x-y)).isSome

private theorem removingLineality_aux_cosetTest (x y : L.G) :
    removingLineality_aux_same L x y ↔ removingLineality_aux_project L x = removingLineality_aux_project L y := by
  change _ ↔ (↑x : removingLineality_aux_Group L) = ↑y
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have hp := IP.preimage_correct L.γ (x-y)
  unfold removingLineality_aux_same
  cases he : IP.preimage L.γ (x-y) with
  | none =>
    rw [he] at hp
    exact ⟨by simp,fun ⟨z,hz⟩ ↦ (hp z hz).elim⟩
  | some z =>
    rw [he] at hp
    exact ⟨fun _ ↦ ⟨z,hp.1⟩,fun _ ↦ rfl⟩

private def removingLineality_aux_reps := Search.unique (removingLineality_aux_same L) (List.ofFn L.e)

private def removingLineality_aux_atIndex (i : Fin (removingLineality_aux_reps L).length) :=
  removingLineality_aux_project L ((removingLineality_aux_reps L).get i)

private theorem removingLineality_aux_bijective : Function.Bijective (removingLineality_aux_atIndex L) := by
  constructor
  · have hn : ((removingLineality_aux_reps L).map (removingLineality_aux_project L)).Nodup :=
      Search.nodup_unique _ _ (removingLineality_aux_cosetTest L) _
    intro i j h
    let f : Fin (removingLineality_aux_reps L).length →
        Fin ((removingLineality_aux_reps L).map (removingLineality_aux_project L)).length :=
      fun i ↦ ⟨i,by simp⟩
    have he : f i = f j := hn.get_inj_iff.mp (by simpa [f,removingLineality_aux_atIndex] using h)
    have hf := congrArg Fin.val he
    exact Fin.ext hf
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (removingLineality_aux_H L) z
  obtain ⟨y,hy,he⟩ := Search.unique_rep _ _ (removingLineality_aux_cosetTest L) (List.ofFn L.e)
    (List.mem_ofFn.mpr (L.e.surjective x))
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  exact ⟨i,he⟩

private def removingLineality_aux_numbering :=
  Equiv.ofBijective (removingLineality_aux_atIndex L) (removingLineality_aux_bijective L)

private theorem removingLineality_aux_number_match (x : L.G) (i : Fin (removingLineality_aux_reps L).length) :
    removingLineality_aux_same L x ((removingLineality_aux_reps L).get i) ↔
      i = (removingLineality_aux_numbering L).symm (removingLineality_aux_project L x) := by
  rw [removingLineality_aux_cosetTest,Equiv.eq_symm_apply]
  exact eq_comm

private theorem removingLineality_aux_lift {x : L.G} (h : removingLineality_aux_project L x = 0) :
    labelHom L.γ ((IP.preimage L.γ x).getD 0) = x := by
  have hx : x ∈ removingLineality_aux_H L := (QuotientAddGroup.eq_zero_iff x).mp h
  have hh := IP.preimage_correct L.γ x
  cases he : IP.preimage L.γ x with
  | none =>
    rw [he] at hh
    obtain ⟨z,hz⟩ := hx
    exact (hh z hz).elim
  | some z =>
    rw [he] at hh
    exact hh.1

private def removingLineality_aux_quot {s : ℕ} (g : Vec L.G s) : Labelling.{0} s :=
  ⟨_,_,inferInstance,removingLineality_aux_numbering L,
    removingLineality_aux_project L ∘ g,removingLineality_aux_project L L.r⟩
end

section
variable {Ω : Type*} {E : Env Ω} {n s : Ω → ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {x : ∀ u, (L u).G}
  {g : ∀ u, Vec (L u).G (s u)}
  (h : SP E (fun u ↦ (L u).input)) (hs : ∀ u, E.oracle u = silent)

include h hs

private theorem removingLineality_aux_comparison :
    Comparison E (fun u ↦ Value.element (L u).e) (fun u ↦ removingLineality_aux_same (L u)) := by
  intro _ F _ l a b ha hb
  have hc := (h.labellingGroup.pull l).groupSub ha hb
  have ht := (h.fst.pull l).both ((h.snd.fst.pull l).both hc)
  have hp := Run.labelPreimage (L := fun i ↦ { L _ with r := a i - b i }) ht (l.silent hs)
  exact hp.share (l.silent hs) fun _ t hv ↦ hv.fst.integer (t.silent (l.silent hs))

private theorem removingLineality_aux_repsProgram :
    ISP E (fun u ↦ .list (Value.element (L u).e) (removingLineality_aux_reps (L u))) := by
  refine Comparison.uniqueList (removingLineality_aux_comparison h hs) hs ?_
  have he : SP E (fun u ↦ .vec (L u).m fun j ↦ .element (L u).e ((L u).e j)) :=
    h.fst.len.vec fun _ _ hj ↦ hj.congr fun _ ↦ by simp [Value.element]
  exact he.congr fun u ↦ by rw [Value.list_fn]

variable (hr : SP E (fun u ↦ .list (Value.element (L u).e) (removingLineality_aux_reps (L u))))

include hr

private theorem removingLineality_aux_number (hx : SP E (fun u ↦ .element (L u).e (x u))) :
    ISP E (fun u ↦ .element (removingLineality_aux_numbering (L u))
      (removingLineality_aux_project (L u) (x u))) := by
  refine ISP.locate hs hr.len fun F l hi ↦ ?_
  have hc := removingLineality_aux_comparison h hs l _ _ (hx.pull l)
    ((hr.pull l).listGet (i := fun i ↦ i.2) hi)
  exact hc.congr fun i ↦ by
    apply congrArg Value.bit
    rw [Bool.eq_iff_iff, decide_eq_true_eq, removingLineality_aux_number_match]

private theorem removingLineality_aux_table :
    ISP E (fun u ↦ .fixedTable (removingLineality_aux_numbering (L u))) := by
  refine (hr.len.integer hs).vec fun F l hi ↦ ?_
  have ha := (hr.pull l).listGet (i := fun i ↦ i.2) hi
  refine ((hr.len.pull l).integer (l.silent hs)).vec fun U r hj ↦ ?_
  have ht := r.trans l
  have hc := (hr.pull ht).listGet (i := fun j ↦ j.2) hj
  have hp := removingLineality_aux_number (h.pull ht) (ht.silent hs) (hr.pull ht)
    ((h.labellingGroup.pull ht).plus (ha.pull r) hc)
  exact hp.congr fun i ↦ by rw [map_add]; rfl

private theorem removingLineality_aux_images (hg : SP E (fun u ↦ .labels (L u).e (g u))) :
    ISP E (fun u ↦ .labels (removingLineality_aux_numbering (L u))
      (removingLineality_aux_project (L u) ∘ g u)) := by
  refine (hg.len.integer hs).vec fun F l hi ↦ ?_
  exact removingLineality_aux_number (h.pull l) (l.silent hs) (hr.pull l)
    ((hg.pull l).get (i := fun i ↦ i.2) hi)

omit hr in
private theorem removingLineality_aux_quotProgram (hg : SP E (fun u ↦ .labels (L u).e (g u))) :
    ISP E (fun u ↦ (removingLineality_aux_quot (L u) (g u)).input) := by
  refine (removingLineality_aux_repsProgram h hs).share hs fun U l hx ↦ ?_
  have ht := l.silent hs
  exact (removingLineality_aux_table (h.pull l) ht hx).pair
    ((removingLineality_aux_images (h.pull l) ht hx (hg.pull l)).pair
      (removingLineality_aux_number (h.pull l) ht hx (h.snd.snd.pull l)))

end

/-! Kernel labels and exact lifts. The same correction works for target zero
when the answer contains an improving direction. -/

section
variable {n s p : ℕ} {G : Type} [AddCommGroup G]

private def removingLineality_aux_pull (M : Mat ℤ n s) (g : Vec G n) := fun j ↦ evaluate g (M.col j)

private theorem removingLineality_aux_eval (M : Mat ℤ n s) (g : Vec G n) (y : Vec ℤ s) :
    labelHom (removingLineality_aux_pull M g) y = labelHom g (M *ᵥ y) := by
  have he : removingLineality_aux_pull M g = coordinates ((labelHom g).comp M.mulVecLin.toAddMonoidHom) := by
    funext j
    change labelHom g (M.col j) = labelHom g (M *ᵥ Pi.single j 1)
    rw [mulVec_single_one]
  rw [he, evaluate_coordinates]
  rfl

variable (L : Labelling.{0} n) (P : Mat ℤ n s) (Q : Mat ℤ s n)

private abbrev removingLineality_aux_R := (1 : Mat ℤ n n) - P * Q

private abbrev removingLineality_aux_kernel : Labelling.{0} n :=
  {L with γ := removingLineality_aux_pull (removingLineality_aux_R P Q) L.γ}

private abbrev removingLineality_aux_labels :=
  removingLineality_aux_quot (removingLineality_aux_kernel L P Q) (removingLineality_aux_pull P L.γ)
private abbrev removingLineality_aux_π := removingLineality_aux_project (removingLineality_aux_kernel L P Q)

private theorem removingLineality_aux_ker (g : L.G) : removingLineality_aux_π L P Q g = 0 ↔
    ∃ z, evaluate L.γ (removingLineality_aux_R P Q *ᵥ z) = g := by
  change (↑g : removingLineality_aux_Group (removingLineality_aux_kernel L P Q)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact exists_congr fun z ↦ congrArg (· = g)
    (removingLineality_aux_eval (removingLineality_aux_R P Q) L.γ z) |>.to_iff

private theorem removingLineality_aux_quotient : QuotientLabels L (removingLineality_aux_labels L P Q) P Q :=
  ⟨removingLineality_aux_π L P Q, QuotientAddGroup.mk'_surjective _,
    removingLineality_aux_ker L P Q, rfl, fun _ ↦ rfl⟩

private theorem removingLineality_aux_label (y : Vec ℤ s) :
    evaluate (removingLineality_aux_labels L P Q).γ y =
      removingLineality_aux_π L P Q (labelHom L.γ (P *ᵥ y)) := by
  rw [← removingLineality_aux_eval]
  change evaluate (removingLineality_aux_π L P Q ∘ removingLineality_aux_pull P L.γ) y = _
  simp [evaluate, labelHom]

private theorem removingLineality_aux_split (x : Vec ℤ n) :
    P *ᵥ Q *ᵥ x + removingLineality_aux_R P Q *ᵥ x = x := by
  rw [removingLineality_aux_R, sub_mulVec, one_mulVec, mulVec_mulVec, add_sub_cancel]

private theorem removingLineality_aux_annul {A : Mat ℤ p n} (h : A * P * Q = A) :
    A * removingLineality_aux_R P Q = 0 := by
  rw [removingLineality_aux_R, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self]

private theorem removingLineality_aux_down (x : Vec ℤ n) (h : evaluate L.γ x = L.r) :
    evaluate (removingLineality_aux_labels L P Q).γ (Q *ᵥ x) = (removingLineality_aux_labels L P Q).r := by
  rw [removingLineality_aux_label]
  have he : labelHom L.γ x = L.r := h
  have hz := (removingLineality_aux_ker L P Q _).mpr ⟨x,rfl⟩
  change _ = removingLineality_aux_π L P Q L.r
  rw [← he]
  change removingLineality_aux_π L P Q (labelHom L.γ (removingLineality_aux_R P Q *ᵥ x)) = 0 at hz
  conv => rhs; rw [← removingLineality_aux_split P Q x, map_add, map_add, hz, add_zero]

private def removingLineality_aux_gap (t : L.G) (y : Vec ℤ s) := t - evaluate L.γ (P *ᵥ y)

private def removingLineality_aux_back (t : L.G) (y : Vec ℤ s) :=
  P *ᵥ y + removingLineality_aux_R P Q *ᵥ
    (IP.preimage (removingLineality_aux_kernel L P Q).γ (removingLineality_aux_gap L P t y)).getD 0

private theorem removingLineality_aux_backLabel (t : L.G) (y : Vec ℤ s)
    (h : evaluate (removingLineality_aux_labels L P Q).γ y = removingLineality_aux_π L P Q t) :
    evaluate L.γ (removingLineality_aux_back L P Q t y) = t := by
  rw [removingLineality_aux_label] at h
  have hz : removingLineality_aux_π L P Q (removingLineality_aux_gap L P t y) = 0 := by
    change removingLineality_aux_π L P Q (t - labelHom L.γ (P *ᵥ y)) = 0
    rw [map_sub, h, sub_self]
  have he : labelHom (removingLineality_aux_pull (removingLineality_aux_R P Q) L.γ)
      ((IP.preimage (removingLineality_aux_kernel L P Q).γ
        (removingLineality_aux_gap L P t y)).getD 0) = removingLineality_aux_gap L P t y :=
    removingLineality_aux_lift _ hz
  rw [removingLineality_aux_eval] at he
  change labelHom L.γ _ = _
  rw [removingLineality_aux_back, map_add, he]
  exact add_sub_cancel _ _

private theorem removingLineality_aux_backQ (h : Q * P = 1) (t : L.G) (y : Vec ℤ s) :
    Q *ᵥ removingLineality_aux_back L P Q t y = y := by
  rw [removingLineality_aux_back, mulVec_add, mulVec_mulVec, h, one_mulVec, mulVec_mulVec,
    removingLineality_aux_annul P Q (by rw [h, Matrix.one_mul]), Matrix.zero_mulVec, add_zero]

private theorem removingLineality_aux_backA {A : Mat ℤ p n} (h : A * P * Q = A) (t : L.G) (y : Vec ℤ s) :
    A *ᵥ removingLineality_aux_back L P Q t y = (A * P) *ᵥ y := by
  rw [removingLineality_aux_back, mulVec_add, mulVec_mulVec, mulVec_mulVec, removingLineality_aux_annul P Q h,
    Matrix.zero_mulVec, add_zero]

private theorem removingLineality_aux_image {A : Mat ℤ p n} (hp : Q * P = 1) (ha : A * P * Q = A)
    (l u : Vec (Option ℤ) p) : FeasibleImage L (removingLineality_aux_labels L P Q) A P Q l u := by
  intro y
  constructor
  · rintro ⟨hw,ht⟩
    exact ⟨removingLineality_aux_back L P Q L.r y, by rwa [removingLineality_aux_backA _ _ _ ha],
      removingLineality_aux_backLabel _ _ _ _ _ ht,
      removingLineality_aux_backQ _ _ _ hp _ _⟩
  · rintro ⟨x,hw,ht,rfl⟩
    exact ⟨by rwa [mulVec_mulVec,ha],removingLineality_aux_down _ _ _ x ht⟩

end

/-! Use a common positive denominator for the cost on the section. -/

section
variable {s n : ℕ} (c : Fractions n) (P : Mat ℤ n s) (Q : Mat ℤ s n)

private def removingLineality_aux_price : Fractions s :=
  ⟨fun j ↦ clearVec c ⬝ᵥ P.col j, fun _ ↦ factor c, fun _ ↦ positive c⟩

private theorem removingLineality_aux_priceVal :
    (removingLineality_aux_price c P).val = removingLineality_aux_pull P c.val := by
  funext j
  rw [removingLineality_aux_pull, evaluate_eq_dot]
  change ((clearVec c ⬝ᵥ P.col j : ℤ) : ℚ) / factor c = c.val ⬝ᵥ intVec ℚ (P.col j)
  have he : ((clearVec c ⬝ᵥ P.col j : ℤ) : ℚ) =
      intVec ℚ (clearVec c) ⬝ᵥ intVec ℚ (P.col j) := (Int.castRingHom ℚ).map_dotProduct _ _
  rw [he, cleared, smul_dotProduct, smul_eq_mul, mul_div_cancel_left₀ _ (posQ c).ne']

private abbrev removingLineality_aux_drift :=
  ∃ j, removingLineality_aux_pull (removingLineality_aux_R P Q) c.val j ≠ 0
private def removingLineality_aux_cost :=
  if removingLineality_aux_drift c P Q then zeros s else removingLineality_aux_price c P

private theorem removingLineality_aux_free (h : ¬ removingLineality_aux_drift c P Q) (x : Vec ℤ n) :
    labelHom c.val (removingLineality_aux_R P Q *ᵥ x) = 0 := by
  have hz : removingLineality_aux_pull (removingLineality_aux_R P Q) c.val = 0 :=
    funext fun j ↦ by_contra fun h' ↦ h ⟨j,h'⟩
  rw [← removingLineality_aux_eval, hz]
  simp [labelHom]

private theorem removingLineality_aux_downCost (h : ¬ removingLineality_aux_drift c P Q) (x : Vec ℤ n) :
    evaluate (removingLineality_aux_cost c P Q).val (Q *ᵥ x) = evaluate c.val x := by
  rw [removingLineality_aux_cost, ite_eq_right h, removingLineality_aux_priceVal]
  change labelHom (removingLineality_aux_pull P c.val) _ = labelHom c.val x
  rw [removingLineality_aux_eval]
  conv => rhs; rw [← removingLineality_aux_split P Q x, map_add, removingLineality_aux_free c P Q h, add_zero]

variable (L : Labelling.{0} n)

private def removingLineality_aux_escape (h : removingLineality_aux_drift c P Q) : Vec ℤ n :=
  let z := (removingLineality_aux_R P Q).col (Machine.pick h)
  Fintype.card L.G •
    (if removingLineality_aux_pull (removingLineality_aux_R P Q) c.val (Machine.pick h) < 0 then z else -z)

private def removingLineality_aux_ray :=
  if h : removingLineality_aux_drift c P Q then some (removingLineality_aux_escape c P Q L h) else none

private theorem removingLineality_aux_lineCost (hp : Q * P = 1) :
    LinealityCost L c P Q (removingLineality_aux_cost c P Q) (removingLineality_aux_ray c P Q L) := by
  unfold LinealityCost removingLineality_aux_ray removingLineality_aux_cost
  by_cases h : removingLineality_aux_drift c P Q
  · rw [dite_eq_left h, ite_eq_left h]
    refine ⟨?_,zeros_val,?_,?_,?_⟩
    · intro hz
      obtain ⟨j,hj⟩ := h
      apply hj
      rw [removingLineality_aux_pull, ← mulVec_single_one]
      exact hz _
    · have hz : Q *ᵥ (removingLineality_aux_R P Q).col (Machine.pick h) = 0 := by
        rw [← mulVec_single_one, mulVec_mulVec, removingLineality_aux_annul P Q (by rw [hp, Matrix.one_mul]),
          Matrix.zero_mulVec]
      unfold removingLineality_aux_escape
      dsimp only
      rw [mulVec_smul]
      split <;> simp only [mulVec_neg, hz, neg_zero, smul_zero]
    · change labelHom L.γ (removingLineality_aux_escape c P Q L h) = 0
      rw [removingLineality_aux_escape, map_nsmul, card_nsmul_eq_zero]
    · change labelHom c.val (removingLineality_aux_escape c P Q L h) < 0
      rw [removingLineality_aux_escape, map_nsmul]
      apply nsmul_neg _ Fintype.card_ne_zero
      split
      · assumption
      · rename_i hn
        rw [map_neg]
        exact neg_neg_of_pos (lt_of_le_of_ne (not_lt.mp hn) (Ne.symm (pick_spec h)))
  · rw [dite_eq_right h, ite_eq_right h]
    exact ⟨removingLineality_aux_free c P Q h, fun j ↦ congrFun (removingLineality_aux_priceVal c P) j⟩
end

section
variable {p n s : ℕ} (L : Labelling.{0} n) (c : Fractions n) (P : Mat ℤ n s) (Q : Mat ℤ s n)

private def removingLineality_aux_restore : Answer s → Answer n
  | .infeasible => .infeasible
  | .optimal y =>
    if h : removingLineality_aux_drift c P Q then
      .unbounded (removingLineality_aux_back L P Q L.r y) (removingLineality_aux_escape c P Q L h)
    else .optimal (removingLineality_aux_back L P Q L.r y)
  | .unbounded y v => .unbounded (removingLineality_aux_back L P Q L.r y) (removingLineality_aux_back L P Q 0 v)

private theorem removingLineality_aux_correct {A : Mat ℤ p n} (hp : Q * P = 1) (ha : A * P * Q = A)
    (l u : Vec (Option ℤ) p) (a : Answer s)
    (h : RowAnswer (removingLineality_aux_labels L P Q) (removingLineality_aux_cost c P Q) (A * P) l u a) :
    RowAnswer L c A l u (removingLineality_aux_restore L c P Q a) ∧
      LiftsThrough Q (removingLineality_aux_ray c P Q L) a (removingLineality_aux_restore L c P Q a) := by
  have up (y) (hy : Within l u ((A * P) *ᵥ y) ∧
      evaluate (removingLineality_aux_labels L P Q).γ y = (removingLineality_aux_labels L P Q).r) :
      Within l u (A *ᵥ removingLineality_aux_back L P Q L.r y) ∧
        evaluate L.γ (removingLineality_aux_back L P Q L.r y) = L.r :=
    ⟨by rw [removingLineality_aux_backA _ _ _ ha]; exact hy.1, removingLineality_aux_backLabel _ _ _ _ _ hy.2⟩
  have down (x) (hx : Within l u (A *ᵥ x) ∧ evaluate L.γ x = L.r) :=
    (removingLineality_aux_image L P Q hp ha l u (Q *ᵥ x)).mpr ⟨_,hx.1,hx.2,rfl⟩
  cases a with
  | infeasible => exact ⟨fun x hx ↦ h _ (down x hx), trivial⟩
  | optimal y =>
    rw [removingLineality_aux_restore,removingLineality_aux_ray]
    by_cases hd : removingLineality_aux_drift c P Q
    · rw [dite_eq_left hd, dite_eq_left hd]
      have hc := removingLineality_aux_lineCost c P Q L hp
      rw [removingLineality_aux_ray, dite_eq_left hd] at hc
      have hz : A *ᵥ removingLineality_aux_escape c P Q L hd = 0 := by
        calc
          _ = (A * P * Q) *ᵥ removingLineality_aux_escape c P Q L hd := by rw [ha]
          _ = 0 := by rw [← mulVec_mulVec, hc.2.2.1, mulVec_zero]
      exact ⟨⟨up y h.1, ⟨by rw [hz]; simp [Recedes],hc.2.2.2.1⟩,hc.2.2.2.2⟩,
        rfl,removingLineality_aux_backQ _ _ _ hp _ _⟩
    · rw [dite_eq_right hd, dite_eq_right hd]
      refine ⟨⟨up y h.1,fun x hx ↦ ?_⟩,rfl,removingLineality_aux_backQ _ _ _ hp _ _⟩
      rw [← removingLineality_aux_downCost c P Q hd,
        ← removingLineality_aux_downCost c P Q hd x, removingLineality_aux_backQ _ _ _ hp]
      exact h.2 _ (down x hx)
  | unbounded y v =>
    have hd : ¬ removingLineality_aux_drift c P Q := by
      intro hd
      have hc := h.2.2
      simp [removingLineality_aux_cost, hd, evaluate] at hc
    rw [removingLineality_aux_restore,removingLineality_aux_ray,dite_eq_right hd]
    have hl : evaluate (removingLineality_aux_labels L P Q).γ v = removingLineality_aux_π L P Q 0 := by
      rw [map_zero]; exact h.2.1.2
    refine ⟨⟨up y h.1, ⟨?_,removingLineality_aux_backLabel L P Q 0 _ hl⟩,?_⟩,
      rfl,removingLineality_aux_backQ _ _ _ hp _ _,removingLineality_aux_backQ _ _ _ hp _ _⟩
    · rw [removingLineality_aux_backA _ _ _ ha]; exact h.2.1.1
    · rw [← removingLineality_aux_downCost c P Q hd, removingLineality_aux_backQ _ _ _ hp]; exact h.2.2

/-- A separate bit tells recovery whether the following ray field has a vector. -/
private def removingLineality_aux_saved : Value :=
  .pair (.bit (decide (removingLineality_aux_drift c P Q))) (removingLineality_aux_kernel L P Q).input

private def removingLineality_aux_memory : Value :=
  .pair (removingLineality_aux_saved L c P Q) (match removingLineality_aux_ray c P Q L with
    | none => .bit false
    | some r => .pair (.bit true) (.integerVector r))

end

section
variable {Ω : Type*} {E : Env Ω} {n s p : Ω → ℕ}
    {L : ∀ u, Labelling.{0} (n u)} {c : ∀ u, Fractions (n u)}
    {P : ∀ u, Mat ℤ (n u) (s u)} {Q : ∀ u, Mat ℤ (s u) (n u)}
    {A : ∀ u, Mat ℤ (p u) (n u)} {l u' : ∀ u, Vec (Option ℤ) (p u)}

private theorem removingLineality_aux_residualProgram
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .integerMatrix (removingLineality_aux_R (P u) (Q u))) := by
  have a := removingLineality_aux_mul hp hq hp.len
  have b : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (n u) (n u))) := by
    change SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u))))
    exact hp.len.identityMatrix.congr fun u ↦ by simp [overQ,Matrix.map_one]
  refine hp.len.vec fun _ t i ↦ ?_
  have h₁ : SP _ (fun j : Steps n ↦ .heights ((1 : Mat ℤ (n j.1) (n j.1)) j.2)) :=
    (b.pull t).get (i := fun j ↦ j.2) i
  have h₂ : SP _ (fun j : Steps n ↦ .heights ((P j.1 * Q j.1) j.2)) :=
    (a.pull t).get (i := fun j ↦ j.2) i
  exact h₁.subHeights h₂

private theorem removingLineality_aux_pullProgram (h : SP E (fun u ↦ (L u).input))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hs : SP E (fun u ↦ .idx (s u)))
    (he : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .labels (L u).e (removingLineality_aux_pull (P u) (L u).γ)) := by
  refine (hs.integer he).vec fun _ t hj ↦ ?_
  exact (h.pull t).evaluateZ (removingLineality_aux_col (hp.pull t) hj) (t.silent he)

private theorem removingLineality_aux_priceProgram (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hs : SP E (fun u ↦ .idx (s u))) :
    SP E (fun u ↦ .fractions (removingLineality_aux_price (c u) (P u))) := by
  have hx : SP E (fun u ↦ .heights (clearVec (c u))) := clearProgram hc
  exact (hs.vector fun _ t hj ↦ (hx.pull t).dotZ (removingLineality_aux_col (hp.pull t) hj)).both
    (hs.vector fun _ t _ ↦ (factors hc).pull t)

private theorem removingLineality_aux_driftProgram (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .rats (removingLineality_aux_pull (removingLineality_aux_R (P u) (Q u)) (c u).val)) := by
  have h := removingLineality_aux_priceProgram hc (removingLineality_aux_residualProgram hp hq) hp.len
  exact h.fractionValues.congr fun u ↦ by rw [removingLineality_aux_priceVal]

private theorem removingLineality_aux_driftTest (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .bit (decide (removingLineality_aux_drift (c u) (P u) (Q u)))) := by
  have hv := removingLineality_aux_driftProgram hc hp hq
  refine hv.len.any fun D t hj ↦ ?_
  exact (((hv.pull t).entry hj).eqQ (Run.zeroQ D)).neg

private theorem removingLineality_aux_escapeProgram (h : SP E (fun u ↦ (L u).input))
    (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u)))
    (hd : ∀ u, removingLineality_aux_drift (c u) (P u) (Q u)) :
    SP E (fun u ↦ .heights (removingLineality_aux_escape (c u) (P u) (Q u) (L u) (hd u))) := by
  have hv := removingLineality_aux_driftProgram hc hp hq
  have hj := hv.len.selectIndex hd fun D t hx ↦ (((hv.pull t).entry hx).eqQ (Run.zeroQ D)).neg
  have ht := (hv.entry hj).ltQ (Run.zeroQ E)
  have hx := removingLineality_aux_col (removingLineality_aux_residualProgram hp hq) hj
  have hm : SP E (fun u ↦ .rat ((Fintype.card (L u).G : ℤ) : ℚ)) :=
    h.inputOrder.castQ.congr fun _ ↦ by simp
  let z := fun u ↦ (removingLineality_aux_R (P u) (Q u)).col (Machine.pick (hd u))
  have hy : SP E (fun u ↦ .heights
      (if removingLineality_aux_pull (removingLineality_aux_R (P u) (Q u)) (c u).val (Machine.pick (hd u)) < 0
        then z u else -z u)) :=
    (ht.ite hx (negProgram hx)).congr fun _ ↦ by split <;> rfl
  exact (hm.timesHeights hy).congr fun u ↦ by rw [natCast_zsmul]; rfl

private theorem removingLineality_aux_dataProgram (h : SP E (fun u ↦ (L u).input))
    (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .pair (.bit (decide (removingLineality_aux_drift (c u) (P u) (Q u))))
      (match removingLineality_aux_ray (c u) (P u) (Q u) (L u) with
      | none => .bit false
      | some r => .pair (.bit true) (.integerVector r))) := by
  have test := removingLineality_aux_driftTest hc hp hq
  refine test.both (test.branchOn (Q := fun _ _ ↦ True) ?_ ?_)
  · intro D t
    have es := removingLineality_aux_escapeProgram (h.pull t) (hc.pull t) (hp.pull t) (hq.pull t) (fun i ↦ i.2)
    exact ((Run.yes D).both es).congr fun i ↦ by
      rw [removingLineality_aux_ray,dite_eq_left i.2]; rfl
  · intro D t
    exact (Run.no D).congr fun i ↦ by rw [removingLineality_aux_ray,dite_eq_right i.2]

private theorem removingLineality_aux_costProgram (hc : SP E (fun u ↦ .fractions (c u)))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .fractions (removingLineality_aux_cost (c u) (P u) (Q u))) := by
  have hz : SP E (fun u ↦ .fractions (zeros (s u))) :=
    hq.len.zeroHeights.both (hq.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp [zeros])
  have test := removingLineality_aux_driftTest hc hp hq
  exact (test.ite hz (removingLineality_aux_priceProgram hc hp hq.len)).congr fun u ↦ by
    unfold removingLineality_aux_cost
    split <;> rfl

private theorem removingLineality_aux_preProgram (he : ∀ u, E.oracle u = silent)
    (h : SP E (fun u ↦ factorInput (L u) (c u) (A u) (l u) (u' u) (P u) (Q u))) :
    ISP E (fun u ↦ reducedOutput (removingLineality_aux_memory (L u) (c u) (P u) (Q u))
      (removingLineality_aux_labels (L u) (P u) (Q u)) (removingLineality_aux_cost (c u) (P u) (Q u))
      (A u * P u) (l u) (u' u)) := by
  have hp := h.snd.fst
  have hq := h.snd.snd
  have hl := h.fst.fst
  have hc := h.fst.snd.snd.snd.snd
  have hk : ISP E (fun u ↦ (removingLineality_aux_kernel (L u) (P u) (Q u)).input) :=
    (hl.fst.integer he).pair
      ((removingLineality_aux_pullProgram hl (removingLineality_aux_residualProgram hp hq) hp.len he).pair
      (hl.snd.snd.integer he))
  have hg := removingLineality_aux_pullProgram hl hp hq.len he
  have data := removingLineality_aux_dataProgram hl hc hp hq
  have w := removingLineality_aux_costProgram hc hp hq
  have mat := removingLineality_aux_mul h.fst.snd.fst hp hq.len
  have bounds := h.fst.snd.snd
  have b := mat.both (bounds.fst.both (bounds.snd.fst.both w))
  refine (hk.pair hg).share he fun U t hx ↦ ?_
  have ht := t.silent he
  have d := data.pull t
  have lab := removingLineality_aux_quotProgram (L := fun u ↦ removingLineality_aux_kernel (L u) (P u) (Q u))
    (g := fun u ↦ removingLineality_aux_pull (P u) (L u).γ) hx.fst ht hx.snd
  refine ((((d.fst.both hx.fst).both d.snd).integer ht).pair
    (lab.pair ((b.pull t).integer ht))).congr fun u ↦ ?_
  dsimp only [id, reducedOutput, removingLineality_aux_memory]
  cases removingLineality_aux_ray (c u) (P u) (Q u) (L u) <;> rfl

end

/-! Recover each requested target by a preimage in the stored kernel labelling. -/

section
variable {Ω : Type*} {E : Env Ω} {n s : Ω → ℕ}
    {L : ∀ u, Labelling.{0} (n u)} {c : ∀ u, Fractions (n u)}
    {P : ∀ u, Mat ℤ (n u) (s u)} {Q : ∀ u, Mat ℤ (s u) (n u)}
    {a : ∀ u, Answer (s u)} {y v : ∀ u, Vec ℤ (s u)} {x : ∀ u, Vec ℤ (n u)}

private theorem removingLineality_aux_branch {C : Ω → Prop} [DecidablePred C] {z : Ω → Value}
    (test : SP E (fun u ↦ .bit (decide (C u)))) (hs : ∀ u, E.oracle u = silent)
    (yes : ∀ D : Env {u // C u}, Lift D E Subtype.val → ISP D (fun i ↦ z i.1))
    (no : ∀ D : Env {u // ¬ C u}, Lift D E Subtype.val → ISP D (fun i ↦ z i.1)) :
    ISP E z :=
  (test.integer hs).branch (yes _ (E.on_lift _)) (no _ (E.on_lift _))

variable (h : SP E (fun u ↦ (L u).input))
    (hp : SP E (fun u ↦ .integerMatrix (P u))) (hq : SP E (fun u ↦ .integerMatrix (Q u)))
    (hm : SP E (fun u ↦ removingLineality_aux_memory (L u) (c u) (P u) (Q u)))
    (hs : ∀ u, E.oracle u = silent)

include h hp hq hm hs in
private theorem removingLineality_aux_backProgram {t : ∀ u, (L u).G}
    (ht : SP E (fun u ↦ .element (L u).e (t u))) (hy : SP E (fun u ↦ .heights (y u))) :
    ISP E (fun u ↦ .heights (removingLineality_aux_back (L u) (P u) (Q u) (t u) (y u))) := by
  have hx := hp.matrixVecZ hy
  have he := h.evaluateZ hx hs
  refine he.share hs fun D l hv ↦ ?_
  have hg := (h.labellingGroup.pull l).groupSub (ht.pull l) hv
  have hk := hm.fst.snd.pull l
  have hl := hk.fst.both (hk.snd.fst.both hg)
  have hz := Run.labelPreimage
    (L := fun u ↦ {removingLineality_aux_kernel (L u) (P u) (Q u) with
      r := removingLineality_aux_gap (L u) (P u) (t u) (y u)})
    hl (l.silent hs)
  refine hz.share (l.silent hs) fun F k ha ↦ ?_
  have m := k.trans l
  have hc := ((removingLineality_aux_residualProgram hp hq).pull m).matrixVecZ ha.snd
  exact ((hx.pull m).addHeights hc).integer (m.silent hs)

include hm in
private theorem removingLineality_aux_optimalProgram (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ .ipAnswer (if hd : removingLineality_aux_drift (c u) (P u) (Q u) then
      .unbounded (x u) (removingLineality_aux_escape (c u) (P u) (Q u) (L u) hd) else .optimal (x u))) := by
  have test := hm.fst.fst
  refine test.branchOn (Q := fun _ _ ↦ True) ?_ ?_
  · intro D l
    have hr := (hm.snd.pull l).congr (y := fun i ↦ .pair (.bit true)
      (.integerVector (removingLineality_aux_escape (c i.1) (P i.1) (Q i.1) (L i.1) i.2))) fun i ↦ by
        rw [removingLineality_aux_ray,dite_eq_left i.2]
    have yes := Run.yes D
    exact (yes.both (yes.both ((hx.pull l).both hr.snd))).congr fun i ↦ by
      rw [dite_eq_left i.2]; rfl
  · intro D l
    exact ((Run.yes D).both ((Run.no D).both (hx.pull l))).congr fun i ↦ by
      rw [dite_eq_right i.2]; rfl

include h hp hq hm hs in
private theorem removingLineality_aux_optReply (hy : SP E (fun u ↦ .heights (y u))) :
    ISP E (fun u ↦ .ipAnswer (removingLineality_aux_restore (L u) (c u) (P u) (Q u) (.optimal (y u)))) := by
  have hb := removingLineality_aux_backProgram h hp hq hm hs (t := fun u ↦ (L u).r) h.snd.snd hy
  refine hb.share hs fun D l hx ↦ ?_
  exact (removingLineality_aux_optimalProgram (hm.pull l) hx).integer (l.silent hs)

include h hp hq hm hs in
private theorem removingLineality_aux_unbReply (hy : SP E (fun u ↦ .heights (y u)))
    (hv : SP E (fun u ↦ .heights (v u))) :
    ISP E (fun u ↦ .ipAnswer (removingLineality_aux_restore (L u) (c u) (P u) (Q u)
      (.unbounded (y u) (v u)))) := by
  have hb := removingLineality_aux_backProgram h hp hq hm hs (t := fun u ↦ (L u).r) h.snd.snd hy
  have hd := removingLineality_aux_backProgram h hp hq hm hs (t := fun _ ↦ 0) h.labellingGroup.fst hv
  have yes := (Run.yes E).integer hs
  exact yes.pair (yes.pair (hb.pair hd))

private def removingLineality_aux_feas {r : ℕ} : Answer r → Bool
  | .infeasible => false
  | _ => true

private def removingLineality_aux_unb {r : ℕ} : Answer r → Bool
  | .unbounded _ _ => true
  | _ => false

private def removingLineality_aux_point {r : ℕ} : Answer r → Vec ℤ r
  | .optimal z | .unbounded z _ => z
  | _ => 0

private def removingLineality_aux_direction {r : ℕ} : Answer r → Vec ℤ r
  | .unbounded _ d => d
  | _ => 0

private def removingLineality_aux_payload {r : ℕ} (b : Answer r) : Value :=
  .pair (.bit (removingLineality_aux_unb b)) (if removingLineality_aux_unb b then
    .pair (.integerVector (removingLineality_aux_point b)) (.integerVector (removingLineality_aux_direction b))
    else .integerVector (removingLineality_aux_point b))

include h hp hq hm hs in
private theorem removingLineality_aux_dispatch (ha : SP E (fun u ↦ .ipAnswer (a u))) :
    ISP E (fun u ↦ .ipAnswer (removingLineality_aux_restore (L u) (c u) (P u) (Q u) (a u))) := by
  have aa := ha.congr (y := fun u ↦ .pair (.bit (removingLineality_aux_feas (a u)))
      (if removingLineality_aux_feas (a u) then removingLineality_aux_payload (a u) else .bit false))
        fun u ↦ by cases a u <;> rfl
  refine removingLineality_aux_branch aa.fst.holds hs ?_ ?_
  · intro D l
    have hb : SP D (fun i ↦ removingLineality_aux_payload (a i.1)) :=
      (aa.snd.pull l).congr fun i ↦ ite_eq_left i.2
    refine removingLineality_aux_branch hb.fst.holds (l.silent hs) ?_ ?_
    · intro V t
      have k := t.trans l
      have hv := (hb.snd.pull t).congr fun i ↦ ite_eq_left i.2
      have z := removingLineality_aux_unbReply (E := V) (L := fun i ↦ L i.1.1) (c := fun i ↦ c i.1.1)
        (P := fun i ↦ P i.1.1) (Q := fun i ↦ Q i.1.1) (h.pull k) (hp.pull k) (hq.pull k) (hm.pull k)
        (k.silent hs) (y := fun i ↦ removingLineality_aux_point (a i.1.1))
        (v := fun i ↦ removingLineality_aux_direction (a i.1.1)) hv.fst hv.snd
      refine z.congr fun i ↦ ?_
      have hi : removingLineality_aux_unb (a i.1.1) = true := i.2
      cases he : a i.1.1 <;> rw [he] at hi <;> simp [removingLineality_aux_unb] at hi
      rfl
    · intro V t
      have k := t.trans l
      have hv := (hb.snd.pull t).congr fun i ↦ ite_eq_right i.2
      have z := removingLineality_aux_optReply (E := V) (L := fun i ↦ L i.1.1) (c := fun i ↦ c i.1.1)
        (P := fun i ↦ P i.1.1) (Q := fun i ↦ Q i.1.1) (h.pull k) (hp.pull k) (hq.pull k) (hm.pull k)
        (k.silent hs) (y := fun i ↦ removingLineality_aux_point (a i.1.1)) hv
      refine z.congr fun i ↦ ?_
      have hi : removingLineality_aux_unb (a i.1.1) ≠ true := i.2
      have hj : removingLineality_aux_feas (a i.1.1) = true := i.1.2
      cases he : a i.1.1 <;> rw [he] at hi hj <;>
        simp [removingLineality_aux_unb,removingLineality_aux_feas] at hi hj
      rfl
  · intro D l
    refine (((Run.no D).both (Run.no D)).integer (l.silent hs)).congr fun i ↦ ?_
    have hi : removingLineality_aux_feas (a i.1) ≠ true := i.2
    cases he : a i.1 <;> rw [he] at hi <;> simp [removingLineality_aux_feas] at hi
    rfl

end

/-! The forward size is the sum of the dimensions and the group order.
The return program is charged on its entire input, including the saved table. -/

private structure removingLineality_aux_Instance where
  p : ℕ
  n : ℕ
  s : ℕ
  A : Mat ℤ p n
  P : Mat ℤ n s
  Q : Mat ℤ s n
  L : Labelling.{0} n
  c : Fractions n
  l : Vec (Option ℤ) p
  u : Vec (Option ℤ) p

private def removingLineality_aux_input (I : removingLineality_aux_Instance) :=
  factorInput I.L I.c I.A I.l I.u I.P I.Q

private def removingLineality_aux_N (I : removingLineality_aux_Instance) := I.p + I.n + I.s + I.L.m

private def removingLineality_aux_mem (I : removingLineality_aux_Instance) : Value :=
  if I.n = 0 then .pair (.bit false) (.bit false) else removingLineality_aux_memory I.L I.c I.P I.Q

private def removingLineality_aux_output (I : removingLineality_aux_Instance) : Value :=
  if I.n = 0 then .pair (removingLineality_aux_mem I) (rowInput I.L I.c I.A I.l I.u)
  else reducedOutput (removingLineality_aux_mem I) (removingLineality_aux_labels I.L I.P I.Q)
    (removingLineality_aux_cost I.c I.P I.Q) (I.A * I.P) I.l I.u

private theorem removingLineality_aux_inputWords :
    Time removingLineality_aux_N (fun I ↦ (removingLineality_aux_input I).words) := by
  have hp : Time removingLineality_aux_N (fun I ↦ I.p) :=
    Small.base.mono fun I ↦ by unfold removingLineality_aux_N; omega
  have hn : Time removingLineality_aux_N (fun I ↦ I.n) :=
    Small.base.mono fun I ↦ by unfold removingLineality_aux_N; omega
  have hs : Time removingLineality_aux_N (fun I ↦ I.s) :=
    Small.base.mono fun I ↦ by unfold removingLineality_aux_N; omega
  have hm : Time removingLineality_aux_N (fun I ↦ I.L.m) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have pair := fun {x y : removingLineality_aux_Instance → ℕ}
      (a : Time removingLineality_aux_N x) (b : Time removingLineality_aux_N y) ↦
    (a.add b).add (.const 1)
  have mat := fun {x y : removingLineality_aux_Instance → ℕ}
      (a : Time removingLineality_aux_N x) (b : Time removingLineality_aux_N y) ↦
    ((a.mul (pair b b)).add a).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have ends := ((hp.mul (.const 3)).add hp).add (.const 1)
  have w := pair hn hn
  have row := pair lab (pair (mat hp hn) (pair ends (pair ends (pair w w))))
  refine (pair row (pair (mat hn hs) (mat hs hn))).mono fun I ↦ ?_
  have eq (k : ℕ) (f : Fin k → Option ℤ) : (Value.ends f).words = k * 3 + k + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have ma : (Value.integerMatrix I.A).words = _ := Value.mat_words (overQ I.A)
  have mp : (Value.integerMatrix I.P).words = _ := Value.mat_words (overQ I.P)
  have mq : (Value.integerMatrix I.Q).words = _ := Value.mat_words (overQ I.Q)
  simp only [removingLineality_aux_input, factorInput, rowInput, Value.fractions, Value.integerVector,
    Value.words, eq, ma, mp, mq, Value.rats_words]
  have := labelWords I.L
  omega

private abbrev removingLineality_aux_preEnv :=
  make removingLineality_aux_N removingLineality_aux_input removingLineality_aux_inputWords

private theorem removingLineality_aux_forward :
    Act removingLineality_aux_preEnv removingLineality_aux_output := by
  have a : Act removingLineality_aux_preEnv removingLineality_aux_input := Act.arg _ rfl
  refine a.snd.fst.len.byZero ?_ ?_
  · let E := removingLineality_aux_preEnv.on fun I ↦ I.n = 0
    have h : Act E (fun i ↦ removingLineality_aux_input i.val) := Act.arg E rfl
    have f := h.snd.fst.len.bool false
    have he : (fun i : {I : removingLineality_aux_Instance // I.n = 0} ↦ removingLineality_aux_output i.val) =
        fun i ↦ Value.pair (.pair (.bit false) (.bit false))
          (rowInput i.val.L i.val.c i.val.A i.val.l i.val.u) := by
      funext i
      rw [removingLineality_aux_output, ite_eq_left i.2, removingLineality_aux_mem, ite_eq_left i.2]
    rw [he]
    exact (f.pair f).pair h.fst
  · let E := removingLineality_aux_preEnv.on fun I ↦ ¬ I.n = 0
    have h : Act E (fun i ↦ removingLineality_aux_input i.val) := Act.arg E rfl
    refine Act.beginInteger (E := E) h h.fst.snd.snd.snd.snd
      (fun i ↦ Nat.pos_of_ne_zero i.property) ?_
    have m : SP E (fun i ↦ removingLineality_aux_input i.val) := Run.arg E
    have pr := removingLineality_aux_preProgram (E := E) (L := fun i ↦ i.val.L) (c := fun i ↦ i.val.c)
      (P := fun i ↦ i.val.P) (Q := fun i ↦ i.val.Q) (A := fun i ↦ i.val.A)
      (l := fun i ↦ i.val.l) (u' := fun i ↦ i.val.u) (fun _ ↦ rfl) m
    exact pr.congr fun i ↦ by
      rw [removingLineality_aux_output, ite_eq_right i.2, removingLineality_aux_mem, ite_eq_right i.2]

private abbrev removingLineality_aux_Reply := Σ I : removingLineality_aux_Instance, Answer I.s

private def removingLineality_aux_request (J : removingLineality_aux_Reply) :=
  recoveryInput (removingLineality_aux_input J.1) (removingLineality_aux_mem J.1) J.2

private def removingLineality_aux_result (J : removingLineality_aux_Reply) :=
  if J.1.n = 0 then Value.ipAnswer J.2 else
    Value.ipAnswer (removingLineality_aux_restore J.1.L J.1.c J.1.P J.1.Q J.2)

private abbrev removingLineality_aux_postEnv :=
  make (fun J ↦ (removingLineality_aux_request J).words) removingLineality_aux_request Small.base

private theorem removingLineality_aux_backward :
    Act removingLineality_aux_postEnv removingLineality_aux_result := by
  have a : Act removingLineality_aux_postEnv removingLineality_aux_request := Act.arg _ rfl
  refine a.fst.snd.fst.len.byZero ?_ ?_
  · let E := removingLineality_aux_postEnv.on fun J ↦ J.1.n = 0
    have h : Act E (fun i ↦ removingLineality_aux_request i.val) := Act.arg E rfl
    have he : (fun i : {J : removingLineality_aux_Reply // J.1.n = 0} ↦ removingLineality_aux_result i.val) =
        fun i ↦ Value.ipAnswer i.val.2 := by
      funext i
      rw [removingLineality_aux_result, ite_eq_left i.2]
    rw [he]
    exact h.snd.snd
  · let E := removingLineality_aux_postEnv.on fun J ↦ ¬ J.1.n = 0
    have h : Act E (fun i ↦ removingLineality_aux_request i.val) := Act.arg E rfl
    refine Act.beginInteger (E := E) h h.fst.fst.snd.snd.snd.snd
      (fun i ↦ Nat.pos_of_ne_zero i.property) ?_
    have a : SP E (fun i ↦ removingLineality_aux_request i.val) := Run.arg E
    have hm := a.snd.fst.congr fun i ↦ ite_eq_right i.2
    have pr := removingLineality_aux_dispatch (E := E) (L := fun i ↦ i.val.1.L) (c := fun i ↦ i.val.1.c)
      (P := fun i ↦ i.val.1.P) (Q := fun i ↦ i.val.1.Q) (a := fun i ↦ i.val.2)
      a.fst.fst.fst a.fst.snd.fst a.fst.snd.snd hm (fun _ ↦ rfl) a.snd.snd
    exact pr.congr fun i ↦ by rw [removingLineality_aux_result, ite_eq_right i.2]

private theorem removingLineality_aux_code {Ω : Type*} {N : Ω → ℕ} {src y : Ω → Value}
    {h : Time N fun u ↦ (src u).words} (a : Act (make N src h) y) :
    ∃ (q : ICode) (d e : ℕ), ∀ u, Runs q d e (N u) (src u) (· = y u) :=
  a.finish (accept := fun u v ↦ v = y u) fun _ ↦ rfl

private theorem removingLineality_aux_accept {q : ICode} {d e d' e' N : ℕ} {src y : Value} {ok : Value → Prop}
    (h : Runs q d e N src (· = y)) (hd : d ≤ d') (he : e ≤ e') (hy : ok y) :
    Runs q d' e' N src ok := by
  obtain ⟨t,z,ht,hc,hw,hb,rfl⟩ := h
  exact ⟨t,_,ht,hc,hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)),hy⟩

private def removingLineality_aux_returns (post : ICode) (d e : ℕ) :=
  ∀ J, Runs post d e (removingLineality_aux_request J).words (removingLineality_aux_request J)
    (· = removingLineality_aux_result J)

section
variable {post : ICode} {d e : ℕ} (hb : removingLineality_aux_returns post d e)

include hb

/-- With no original variables the rank is zero. Both programs can copy
the interval instance and the answer without creating any numeric register. -/
private theorem removingLineality_aux_empty {p : ℕ} (A : Mat ℤ p 0) (P Q : Mat ℤ 0 0)
    (L : Labelling.{0} 0) (c : Fractions 0) (l u : Vec (Option ℤ) p) :
    LinealityReduction L c A l u P Q post d e
      (removingLineality_aux_output ⟨p,0,0,A,P,Q,L,c,l,u⟩) := by
  have ha : A * P = A := by ext i j; exact Fin.elim0 j
  have hq (x : Vec ℤ 0) : Q *ᵥ x = x := Subsingleton.elim _ _
  refine ⟨L,c,none,.bit false,?_,?_,?_,?_,?_⟩
  · refine ⟨AddMonoidHom.id _,Function.surjective_id,?_,rfl,fun j ↦ Fin.elim0 j⟩
    intro g
    change g = 0 ↔ _
    simp [evaluate,eq_comm]
  · intro y
    rw [ha]
    constructor
    · exact fun h ↦ ⟨y,h.1,h.2,hq y⟩
    · rintro ⟨x,hx,ht,rfl⟩
      rw [hq]; exact ⟨hx,ht⟩
  · exact ⟨fun _ ↦ by simp [evaluate],fun j ↦ Fin.elim0 j⟩
  · rw [ha]; rfl
  · intro ans h
    rw [ha] at h
    have hv : LiftsThrough Q none ans ans := by
      cases ans with
      | infeasible => trivial
      | optimal x => exact ⟨rfl,hq x⟩
      | unbounded x v => exact ⟨rfl,hq x,hq v⟩
    have run := hb ⟨⟨p,0,0,A,P,Q,L,c,l,u⟩,ans⟩
    exact removingLineality_aux_accept run le_rfl le_rfl ⟨ans,rfl,h,hv⟩

private theorem removingLineality_aux_reduction (I : removingLineality_aux_Instance) (hr : (overQ I.A).rank = I.s)
    (hp : I.Q * I.P = 1) (ha : I.A * I.P * I.Q = I.A) :
    LinealityReduction I.L I.c I.A I.l I.u I.P I.Q post d e (removingLineality_aux_output I) := by
  by_cases hn : I.n = 0
  · obtain ⟨p,n,s,A,P,Q,L,c,l,u⟩ := I
    change n = 0 at hn
    change (overQ A).rank = s at hr
    have hs : s = 0 := by
      have h := Matrix.rank_le_card_width (overQ A)
      rw [Fintype.card_fin] at h
      omega
    subst n s
    exact removingLineality_aux_empty hb A P Q L c l u
  refine ⟨removingLineality_aux_labels I.L I.P I.Q,removingLineality_aux_cost I.c I.P I.Q,
    removingLineality_aux_ray I.c I.P I.Q I.L,
    removingLineality_aux_saved I.L I.c I.P I.Q,removingLineality_aux_quotient _ _ _,
    removingLineality_aux_image _ _ _ hp ha _ _,
    removingLineality_aux_lineCost _ _ _ _ hp,?_⟩
  extract_lets mem
  have hm : mem = removingLineality_aux_mem I := by
    unfold mem
    rw [removingLineality_aux_mem, ite_eq_right hn, removingLineality_aux_memory]
  rw [hm]
  refine ⟨ite_eq_right hn,fun ans h ↦ ?_⟩
  have run := hb ⟨I,ans⟩
  have he : removingLineality_aux_result ⟨I,ans⟩ =
      Value.ipAnswer (removingLineality_aux_restore I.L I.c I.P I.Q ans) :=
    ite_eq_right hn
  exact removingLineality_aux_accept run le_rfl le_rfl
    ⟨_,he,removingLineality_aux_correct I.L I.c I.P I.Q hp ha I.l I.u ans h⟩

end

/-- Lemma H.1 (Removing lineality). Construct the integral factors for fixed Δ. Separately,
for arbitrary supplied factors and fixed G, reduce to F using a quotient group and lift every
valid reply. The recovery bound counts the saved memory and the solver reply. -/
theorem removingLineality :
    (∀ Δ : ℕ, 1 ≤ Δ → ∃ (q : ICode) (d e : ℕ), ∀ p n (A : Mat ℤ p n), RankMinors A Δ →
      let s := (overQ A).rank
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (P : Mat ℤ n s) (Q : Mat ℤ s n),
          let F := A * P
          out = factorOutput P Q ∧
          Q * P = 1 ∧ A = F * Q ∧ RankMinors F Δ ∧ (overQ F).rank = s ∧
          Circuits.columns F = Circuits.columns A ∧
          ∀ S, LinearIndepOn ℚ (overQ F).row S ↔ LinearIndepOn ℚ (overQ A).row S) ∧
    ∃ pre post : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e : ℕ,
      ∀ (p n s : ℕ) (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n)
        (L : Labelling.{0} n) (c : Fractions n) (l u : Vec (Option ℤ) p),
        (L.G ≃+ G) → (overQ A).rank = s → Q * P = 1 → A * P * Q = A →
        let input := factorInput L c A l u P Q
        Runs pre d e (p+n+s+L.m) input (LinealityReduction L c A l u P Q post d e) := by
  constructor
  · intro Δ _
    obtain ⟨q,d,e,run⟩ := removingLineality_aux_code (removingLineality_aux_assembled Δ)
    exact ⟨q,d,e,fun p n A ha ↦
      removingLineality_aux_accept (run ⟨p,n,A⟩) le_rfl le_rfl (removingLineality_aux_factors ha)⟩
  obtain ⟨pre,d₁,e₁,fwd⟩ := removingLineality_aux_code removingLineality_aux_forward
  obtain ⟨post,d₂,e₂,bwd⟩ := removingLineality_aux_code removingLineality_aux_backward
  have back : removingLineality_aux_returns post (max d₁ d₂) (max e₁ e₂) := fun J ↦
    removingLineality_aux_accept (bwd J) (le_max_right _ _) (le_max_right _ _) rfl
  refine ⟨pre,post,fun G _ _ ↦ ⟨max d₁ d₂,max e₁ e₂,?_⟩⟩
  intro p n s A P Q L c l u _ hr hp ha
  let I : removingLineality_aux_Instance := ⟨p,n,s,A,P,Q,L,c,l,u⟩
  exact removingLineality_aux_accept (fwd I) (le_max_left _ _) (le_max_left _ _)
    (removingLineality_aux_reduction back I hr hp ha)

end GroupOptimization.GroupConstrainedIP
