import GroupOptimization.GroupConstrainedIP.Lemmas.BlockCircuits
import GroupOptimization.Regular.Structure
import GroupOptimization.GroupConstrainedIP.TestingTotalUnimodularity

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Section 12.1. Sign pattern of the normalized rational matrix. -/
def signMatrix (M : Mat ℚ p n) : Mat ℤ p n :=
  Matrix.of fun i j ↦ if M i j < 0 then -1 else if M i j = 0 then 0 else 1

/-- Equation (12.1). Row and column scales are strictly positive. -/
def Scales (M : Mat ℚ p n) (u : Vec ℚ p) (t : Vec ℚ n) : Prop :=
  (∀ i, 0 < u i) ∧ (∀ j, 0 < t j) ∧
    ∀ i j, M i j = (u i / t j) * (signMatrix M i j : ℚ)

/-- Section 12.1. Explicit fractions, one vector per row. -/
def rationalRows (n : ℕ) (A : Fin p → Fractions n) : Value :=
  .pair (.idx n) (.vec p fun i ↦ .fractions (A i))

/-- Lemma 12.1. Append the indices of the chosen basis in basis order. -/
def scalingInput (A : Fin p → Fractions n) (r : Fin n → Fin p) :=
  Value.pair (rationalRows n A) (.vec n fun j ↦ .idx (r j).val)

/-- Lemma 12.1. The first flag indicates success. With no columns all scales are
implicitly one, including those of zero rows. No register is needed in this case. -/
def ScalingReply (M : Mat ℚ p n) (out : Value) :=
  let tu := TotallyUnimodular (signMatrix M)
  (out = .pair (.bit false) (.bit false) ∧ ¬(tu ∧ ∃ u t, Scales M u t)) ∨
  (tu ∧ ((n = 0 ∧ Scales M 1 1 ∧ out = .pair (.bit true) (.bit false)) ∨
    ∃ (u : Fractions p) (t : Fractions n), Scales M u.val t.val ∧
      out = .pair (.bit true) (.pair (.fractions u) (.fractions t))))

/-- Lemma 12.1. The scaling test on the normalized matrix for any supplied row basis. -/
def ScalingTest (q : ICode) :=
  ∃ d e : ℕ, ∀ (p n : ℕ) (A : Fin p → Fractions n) (r : Fin n → Fin p),
    let C := Matrix.of fun i ↦ (A i).val
    (C.submatrix r id).det ≠ 0 →
    let M := Regular.normalize C r
    Runs q d e (p+n) (scalingInput A r) (ScalingReply M)

open Certificates

private theorem scalingTest_aux_abs (M : Mat ℚ p n) (i j) :
    M i j = |M i j| * (signMatrix M i j : ℚ) := by
  rcases lt_trichotomy (M i j) 0 with h|h|h
  · simp [signMatrix,h,abs_of_neg h]
  · simp [signMatrix,h]
  · simp [signMatrix,h.not_gt,h.ne',abs_of_pos h]

private theorem scalingTest_aux_iff (M : Mat ℚ p n) :
    Regular.Scalable M ↔ TotallyUnimodular (signMatrix M) ∧ ∃ u t, Scales M u t := by
  constructor
  · rintro ⟨T,u,t,ht,hu,hv,he⟩
    have eq : T = signMatrix M := by
      ext i j
      apply Int.cast_injective (α := ℚ)
      apply mul_left_cancel₀ (div_pos (hu i) (hv j)).ne'
      rw [← he]
      by_cases hn : M i j = 0
      · simp [signMatrix,hn]
      have hz : T i j ≠ 0 := fun h ↦ hn (by rw [he,h]; simp)
      have ha : |M i j| = u i / t j := by
        rw [he,abs_mul,abs_of_pos (div_pos (hu i) (hv j)),Regular.tu_entry ht i j hz,mul_one]
      rw [← ha]
      exact scalingTest_aux_abs M i j
    subst T
    exact ⟨ht,u,t,hu,hv,he⟩
  rintro ⟨ht,u,t,hu,hv,he⟩
  exact ⟨_,u,t,ht,hu,hv,he⟩

/-- Propagation equations on the support, multiplied by a common denominator. -/
private def scalingTest_aux_edges (M : Mat ℚ p n) (d : ℚ) : Mat ℚ (p*n) (p+n) :=
  Matrix.of fun l ↦
    let i := (finProdFinEquiv.symm l).1
    let j := (finProdFinEquiv.symm l).2
    Pi.single (Fin.castAdd n i) (if M i j = 0 then 0 else d) -
      Pi.single (Fin.natAdd p j) (d * |M i j|)

private theorem scalingTest_aux_kernel (M : Mat ℚ p n) {d : ℚ} (hd : d ≠ 0)
    (x : Vec ℚ (p+n)) :
    scalingTest_aux_edges M d *ᵥ x = 0 ↔ ∀ i j, M i j ≠ 0 →
      x (Fin.castAdd n i) = |M i j| * x (Fin.natAdd p j) := by
  rw [funext_iff, finProdFinEquiv.surjective.forall, Prod.forall]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  change scalingTest_aux_edges M d (finProdFinEquiv (i,j)) ⬝ᵥ x = 0 ↔ _
  have he : scalingTest_aux_edges M d (finProdFinEquiv (i,j)) =
      Pi.single (Fin.castAdd n i) (if M i j = 0 then 0 else d) -
        Pi.single (Fin.natAdd p j) (d * |M i j|) := by
    ext
    simp only [scalingTest_aux_edges,Matrix.of_apply,Equiv.symm_apply_apply]
  rw [he,sub_dotProduct,single_dotProduct,single_dotProduct,sub_eq_zero]
  by_cases h : M i j = 0 <;> simp [h,mul_assoc,hd]

/-
Propagate the edge ratios simultaneously by projecting onto the kernel of the
edge equations. Each column of the projection satisfies those equations, as
does its absolute value. The projection fixes every solution, so a positive
solution forces each row of the projection to have a nonzero entry.
-/
private def scalingTest_aux_gram (X : Mat ℚ p n) :=
  Resign.reduced X * (Resign.reduced X)ᵀ

private def scalingTest_aux_projection (X : Mat ℚ p n) :=
  |(scalingTest_aux_gram X).det| • Resign.project X

private def scalingTest_aux_weights (X : Mat ℚ p n) (i : Fin n) :=
  ∑ j, |scalingTest_aux_projection X i j|

/-- Each projection column propagates a common ratio on every support edge.
Summing magnitudes gives strictly positive weights wherever any solution is nonzero. -/
private theorem scalingTest_aux_weights_spec (M : Mat ℚ p n) {d : ℚ} (hd : d ≠ 0) :
    let X := scalingTest_aux_edges M d
    let w := scalingTest_aux_weights X
    ((∃ u t, Scales M u t) → ∀ i, 0 < w i) ∧
    ((∀ i, 0 < w i) → Scales M (fun i ↦ w (Fin.castAdd n i)) (fun j ↦ w (Fin.natAdd p j))) := by
  intro X w
  constructor
  · rintro ⟨u,t,hu,ht,he⟩
    have ha : Resign.Active X := by
      refine ⟨Fin.append u t,(scalingTest_aux_kernel M hd _).mpr ?_,?_⟩
      · intro i j hn
        have h : |(signMatrix M i j : ℚ)| = 1 := by
          rcases lt_or_gt_of_ne hn with h|h <;> simp [signMatrix,h,h.not_gt,hn]
        rw [Fin.append_left,Fin.append_right,he,abs_mul,h,mul_one,
          abs_of_pos (div_pos (hu i) (ht j)),div_mul_cancel₀ _ (ht j).ne']
      intro i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact (hu i).ne'
      | right j => rw [Fin.append_right]; exact (ht j).ne'
    intro i
    obtain ⟨j,hj⟩ := ha.hits i
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j ↦ |scalingTest_aux_projection X i j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
    exact abs_pos.mpr (mul_ne_zero (abs_ne_zero.mpr (Resign.reduced_gram X)) hj)
  intro hp
  refine ⟨fun i ↦ hp _,fun j ↦ hp _,fun i j ↦ ?_⟩
  by_cases h : M i j = 0
  · simp [signMatrix,h]
  have he : w (Fin.castAdd n i) = |M i j| * w (Fin.natAdd p j) := by
    unfold w scalingTest_aux_weights
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hl := (scalingTest_aux_kernel M hd _).mp (Resign.lands X k) i j h
    simp only [Matrix.col,Matrix.transpose_apply] at hl
    simp only [scalingTest_aux_projection, Matrix.smul_apply,smul_eq_mul,hl,abs_mul,abs_abs]
    ring
  dsimp only
  rw [he,mul_div_cancel_right₀ _ (hp _).ne']
  exact scalingTest_aux_abs M i j

private def scalingTest_aux_matrix (A : Fin p → Fractions n) : Mat ℚ p n :=
  Matrix.of fun i ↦ (A i).val

private def scalingTest_aux_factor (A : Fin p → Fractions n) : ℚ :=
  ∏ i, (factor (A i) : ℚ)

private def scalingTest_aux_d (A : Fin p → Fractions n) (r : Fin n → Fin p) :=
  |Regular.minor (scalingTest_aux_factor A • scalingTest_aux_matrix A) r|

/-- Clearing all input denominators preserves the normalized matrix. The
basis determinant of the cleared matrix clears every ratio by row exchange. -/
private theorem scalingTest_aux_d_spec (A : Fin p → Fractions n) (r : Fin n → Fin p)
    (hr : Regular.minor (scalingTest_aux_matrix A) r ≠ 0) :
    let d := scalingTest_aux_d A r
    let M := Regular.normalize (scalingTest_aux_matrix A) r
    d ≠ 0 ∧ ∃ Z : Mat ℤ (p*n) (p+n), overQ Z = scalingTest_aux_edges M d := by
  intro d M
  let C := scalingTest_aux_matrix A
  let a := scalingTest_aux_factor A
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (posQ _).ne'
  let W : Mat ℤ p n := Matrix.of fun i j ↦
    (∏ l ∈ Finset.univ.erase i, (factor (A l) : ℤ)) * clearVec (A i) j
  have hw : overQ W = a • C := by
    ext i j
    have h := congrFun (cleared (A i)) j
    change (clearVec (A i) j : ℚ) = (factor (A i) : ℚ) * C i j at h
    simp only [W,overQ,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,Int.cast_mul,
      Int.cast_prod,Int.cast_natCast,h,Matrix.smul_apply,smul_eq_mul]
    rw [← mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rfl
  have det (s : Fin n → Fin p) :
      ((W.submatrix s id).det : ℚ) = a^n * Regular.minor C s := by
    rw [Int.cast_det]
    change ((overQ W).submatrix s id).det = _
    rw [hw]
    change (a • C.submatrix s id).det = _
    rw [Matrix.det_smul,Fintype.card_fin]
    rfl
  have hd : d = |((W.submatrix r id).det : ℚ)| := by
    rw [Int.cast_det]
    change _ = |((overQ W).submatrix r id).det|
    rw [hw]; rfl
  refine ⟨by rw [hd,det]; exact abs_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hr),?_⟩
  let b := |(W.submatrix r id).det|
  let z := fun i j ↦ |(W.submatrix (Function.update r j i) id).det|
  have hb : (b : ℚ) = d := by rw [hd, ← Int.cast_abs]
  have hz (i j) : (z i j : ℚ) = d * |M i j| := by
    unfold z
    rw [Int.cast_abs,det,Regular.minor_update hr,hd,det,abs_mul,abs_mul,abs_mul]
    unfold M C
    ring
  refine ⟨Matrix.of fun l ↦
    let i := (finProdFinEquiv.symm l).1
    let j := (finProdFinEquiv.symm l).2
    Pi.single (Fin.castAdd n i) (if M i j = 0 then 0 else b) -
      Pi.single (Fin.natAdd p j) (z i j),?_⟩
  ext l k
  simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,Matrix.of_apply,scalingTest_aux_edges,
    Pi.sub_apply,Pi.single_apply,Int.cast_sub,apply_ite ((↑) : ℤ → ℚ),hb,hz,Int.cast_zero]

/-- The Gram determinant clears the projection entries. Consequently the
weights can be displayed as fractions with denominator one. -/
private theorem scalingTest_aux_integral (X : Mat ℚ p n)
    (hx : ∃ Z : Mat ℤ p n, overQ Z = X) :
    ∃ z : Vec ℤ n, intVec ℚ z = scalingTest_aux_weights X := by
  obtain ⟨Z,hz⟩ := hx
  let W := Z.submatrix (Greedy.order X ∅ rfl) id
  let G := W * Wᵀ
  have hw : overQ W = Resign.reduced X := by
    change (overQ Z).submatrix _ id = _
    rw [hz]; rfl
  have hg : overQ G = scalingTest_aux_gram X := by
    change overQ (W * Wᵀ) = _
    rw [overQ,Matrix.map_mul]
    change overQ W * (overQ W)ᵀ = _
    rw [hw]; rfl
  have hn : G.det ≠ 0 := by
    have h : (overQ G).det ≠ 0 := hg.symm ▸ Resign.reduced_gram X
    rw [← Lattice.Inverse.detCast] at h
    exact_mod_cast h
  let D := Lattice.Inverse.ofDet hn
  let V : Mat ℤ n n := (D.den : ℤ) • (1 : Mat ℤ n n) - Wᵀ * D.num * W
  have hv : overQ V = scalingTest_aux_projection X := by
    have hu : overQ ((D.den : ℤ) • (1 : Mat ℤ n n)) = (D.den : ℚ) • (1 : Mat ℚ n n) := by
      ext i j
      simp only [overQ,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> simp
    have hs : overQ V = overQ ((D.den : ℤ) • (1 : Mat ℤ n n)) -
        (overQ W)ᵀ * overQ D.num * overQ W := by
      have hm : overQ (Wᵀ * D.num * W) = (overQ W)ᵀ * overQ D.num * overQ W := by
        unfold overQ
        rw [Matrix.map_mul,Matrix.map_mul]
        rfl
      rw [← hm]
      ext
      simp [V,overQ]
    rw [hs,hu,D.num_cast,hw,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,D.den_cast,hg]
    rfl
  refine ⟨fun i ↦ ∑ j, |V i j|,?_⟩
  funext i
  rw [scalingTest_aux_weights,← hv]
  simp [intVec,overQ]

section
variable {Ω : Type} {E : Env Ω} {P N : Ω → ℕ} {M : ∀ i, Mat ℚ (P i) (N i)}
  {A : ∀ i, Fin (P i) → Fractions (N i)} {r : ∀ i, Fin (N i) → Fin (P i)}

private theorem scalingTest_aux_read (ha : SP E (fun i ↦ rationalRows (N i) (A i))) :
    SP E (fun i ↦ .mat (scalingTest_aux_matrix (A i))) :=
  ha.snd.len.vec fun _ l hi ↦ ((ha.snd.pull l).get (i := Sigma.snd) hi).fractionValues

private theorem scalingTest_aux_normalize (ha : SP E (fun i ↦ scalingInput (A i) (r i)))
    (hr : ∀ i, Regular.minor (scalingTest_aux_matrix (A i)) (r i) ≠ 0) :
    SP E (fun i ↦ .mat (Regular.normalize (scalingTest_aux_matrix (A i)) (r i))) ∧
    SP E (fun i ↦ .rat (scalingTest_aux_d (A i) (r i))) := by
  have hc := scalingTest_aux_read ha.fst
  have hb : SP E (fun i ↦ .indices (fun j ↦ (r i j).val)) := ha.snd
  have hf : SP E (fun i ↦ .rats (fun j ↦ (factor (A i j) : ℚ))) :=
    hc.len.vector fun _ l hi ↦ factors ((ha.fst.snd.pull l).get (i := Sigma.snd) hi)
  exact ⟨hc.matrixMul ((hc.pickRows hb).invertQ hr) hb.len,
    ((hc.matrixScale hf.prodQArray).pickRows hb).determinant.absQ⟩

private theorem scalingTest_aux_sign (hm : SP E (fun i ↦ .mat (M i))) :
    SP E (fun i ↦ .integerMatrix (signMatrix (M i))) := by
  refine hm.len.vec fun _ l hi ↦ ?_
  have hr := (hm.pull l).line hi
  refine hr.len.vector fun D t hj ↦ ?_
  have x := (hr.pull t).entry hj
  have y := (x.eqQ (Run.zeroQ D)).iteQ (Run.zeroQ D) (Run.oneQ D)
  exact ((x.ltQ (Run.zeroQ D)).iteQ (Run.oneQ D).negQ y).congr fun _ ↦ by
    simp [signMatrix,apply_ite ((↑) : ℤ → ℚ)]

private theorem scalingTest_aux_edgesProgram {d : Ω → ℚ}
    (hn : SP E (fun u ↦ .idx (N u))) (hm : SP E (fun u ↦ .mat (M u)))
    (hd : SP E (fun u ↦ .rat (d u))) :
    SP E (fun u ↦ .mat (scalingTest_aux_edges (M u) (d u))) := by
  refine (hm.len.mul hn).vec fun F l hl ↦ ?_
  have row := (hn.pull l).unpackRow (hm.len.pull l) hl
  have col := (hn.pull l).unpackVertex (hm.len.pull l) hl
  have m := ((hm.pull l).line row).entry col
  have a := (m.eqQ (Run.zeroQ F)).iteQ (Run.zeroQ F) (hd.pull l)
  have b := (hd.pull l).mulQ m.absQ
  have ri : SP F (fun i ↦ .idx (Fin.castAdd (N i.1) (finProdFinEquiv.symm i.2).1).val) := row
  have ci : SP F (fun i ↦ .idx (Fin.natAdd (P i.1) (finProdFinEquiv.symm i.2).2).val) :=
    (hm.len.pull l).add col
  refine ((hm.len.add hn).pull l).vector fun G t hi ↦ ?_
  have x := (hi.eqFin (ri.pull t)).iteQ (a.pull t) (Run.zeroQ G)
  have y := (hi.eqFin (ci.pull t)).iteQ (b.pull t) (Run.zeroQ G)
  exact (x.subQ y).congr fun _ ↦ by
    simp only [scalingTest_aux_edges,Matrix.of_apply,Pi.sub_apply,Pi.single_apply]

private theorem scalingTest_aux_weightsProgram
    (hn : SP E (fun u ↦ .idx (N u))) (hm : SP E (fun u ↦ .mat (M u))) :
    SP E (fun u ↦ .rats (scalingTest_aux_weights (M u))) := by
  have hw : SP E (fun u ↦ .mat (Resign.reduced (M u))) :=
    hm.pickRows (hm.greedyOrder hm.len.empty (fun _ ↦ rfl))
  have hp := (Resign.projectProgram hm hn).matrixScale hw.rowGram.determinant.absQ
  refine hn.vector fun _ l hi ↦ ?_
  have hr := (hp.pull l).line hi
  exact hr.len.sumQ fun _ t hj ↦ ((hr.pull t).entry hj).absQ

private def scalingTest_aux_display (z : Vec ℤ n) : Fractions n :=
  ⟨z,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩

private theorem scalingTest_aux_displayProgram {z : ∀ u, Vec ℤ (N u)}
    (h : SP E (fun i ↦ .rats (intVec ℚ (z i)))) :
    SP E (fun i ↦ .fractions (scalingTest_aux_display (z i))) := by
  have hw : SP E (fun i ↦ .rats (fun _ : Fin (N i) ↦ ((1 : ℕ) : ℚ))) :=
    h.len.vector fun D _ _ ↦ by simpa using Run.oneQ D
  exact h.both hw

private theorem scalingTest_aux_solve (ha : SP E (fun i ↦ scalingInput (A i) (r i)))
    (hr : ∀ i, Regular.minor (scalingTest_aux_matrix (A i)) (r i) ≠ 0) :
    ∃ y, SP E y ∧ ∀ i, let B := Regular.normalize (scalingTest_aux_matrix (A i)) (r i)
      TotallyUnimodular (signMatrix B) → ScalingReply B (y i) := by
  let B := fun i ↦ Regular.normalize (scalingTest_aux_matrix (A i)) (r i)
  let d := fun i ↦ scalingTest_aux_d (A i) (r i)
  let X := fun i ↦ scalingTest_aux_edges (B i) (d i)
  have hs := fun i ↦ scalingTest_aux_d_spec (A i) (r i) (hr i)
  choose z hz using fun i ↦ scalingTest_aux_integral (X i) (hs i).2
  obtain ⟨hm,hd⟩ := scalingTest_aux_normalize ha hr
  have hn := ha.fst.fst
  have hp := hm.len
  have hw : SP E (fun i ↦ .rats (intVec ℚ (z i))) :=
    (scalingTest_aux_weightsProgram (hp.add hn)
      (scalingTest_aux_edgesProgram hn hm hd)).congr fun i ↦ congrArg Value.rats (hz i).symm
  let u := fun i ↦ scalingTest_aux_display (fun j : Fin (P i) ↦ z i (Fin.castAdd (N i) j))
  let t := fun i ↦ scalingTest_aux_display (fun j : Fin (N i) ↦ z i (Fin.natAdd (P i) j))
  have hu : SP E (fun i ↦ .fractions (u i)) := by
    apply scalingTest_aux_displayProgram
    exact hp.vector fun _ l hi ↦ (hw.pull l).entry (j := fun i : Steps P ↦ Fin.castAdd (N i.1) i.2) hi
  have ht : SP E (fun i ↦ .fractions (t i)) := by
    apply scalingTest_aux_displayProgram
    exact hn.vector fun _ l hi ↦ (hw.pull l).entry (j := fun i : Steps N ↦ Fin.natAdd (P i.1) i.2)
      ((hp.pull l).add hi)
  have test := hw.len.all (R := fun i j ↦ 0 < intVec ℚ (z i) j)
    fun D l hi ↦ (Run.zeroQ D).ltQ ((hw.pull l).entry hi)
  refine ⟨_,test.ite ((Run.yes E).both (hu.both ht)) ((Run.no E).both (Run.no E)),?_⟩
  intro i _ htu
  have h := scalingTest_aux_weights_spec (B i) (hs i).1
  split
  · rename_i hpos
    refine .inr ⟨htu,.inr ⟨u i,t i,?_,rfl⟩⟩
    have eq (j) : scalingTest_aux_weights (X i) j = (z i j : ℚ) := congrFun (hz i).symm j
    have pos : ∀ j, 0 < scalingTest_aux_weights (X i) j := fun j ↦ by rw [eq]; exact hpos j
    have hv := h.2 pos
    change Scales (B i) (fun j ↦ scalingTest_aux_weights (X i) (Fin.castAdd _ j))
      (fun j ↦ scalingTest_aux_weights (X i) (Fin.natAdd _ j)) at hv
    have val {m : ℕ} (v : Vec ℤ m) : (scalingTest_aux_display v).val = fun j ↦ (v j : ℚ) := by
      funext j
      simp [scalingTest_aux_display,Fractions.val]
    simpa only [eq,u,t,val] using hv
  · rename_i hneg
    exact .inl ⟨rfl,fun h' ↦ hneg (by rw [hz]; exact h.1 h'.2)⟩

end

section
variable {Ω : Type} {E : Env Ω} {x y : Ω → Value} {s : Ω → ℕ} {P : Ω → Value → Prop}

private theorem scalingTest_aux_call {q : ICode} {d e : ℕ} (h : Act E x) (hs : Time E.N s)
    (run : ∀ i, Runs q d e (s i) (x i) (P i)) :
    ∃ z, Act E z ∧ ∀ i, P i (z i) := by
  obtain ⟨_,hx⟩ := h
  choose t z he _ ht hb ok using run
  refine ⟨z,⟨_,hx.comp (q := q) ⟨t,he,?_,?_⟩⟩,ok⟩
  · exact ((hs.add (.const 2)).pow d).mono fun i ↦ by simpa using ht i
  exact (((hs.of_time.add hx.out.2).add (.const 2)).pow e).mono fun i ↦ by simpa using hb i

private theorem scalingTest_aux_congr (h : Act E x) (he : ∀ i, x i = y i) : Act E y :=
  funext he ▸ h

private theorem scalingTest_aux_on (h : Act E x) (C : Ω → Prop) :
    Act (E.on C) (fun i ↦ x i.val) := by
  obtain ⟨q,t,h,ht,hb⟩ := h
  exact ⟨q,t ∘ Subtype.val,fun i ↦ h i.val,ht.pull Subtype.val,hb.pull Subtype.val⟩

private theorem scalingTest_aux_branch {C : Ω → Prop} [DecidablePred C]
    (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : ∃ a, Act (E.on C) a ∧ ∀ i, P i.val (a i))
    (no : ∃ b, Act (E.on fun i ↦ ¬ C i) b ∧ ∀ i, P i.val (b i)) :
    ∃ y, Act E y ∧ ∀ i, P i (y i) := by
  obtain ⟨_,test⟩ := h
  obtain ⟨a,ha,va⟩ := yes
  obtain ⟨b,hb,vb⟩ := no
  let z := fun i ↦ if t : C i then a ⟨i,t⟩ else b ⟨i,t⟩
  refine ⟨z,Seed.Integral.split (E := E) (C := C) test ?_ ?_,fun i ↦ ?_⟩
  · exact scalingTest_aux_congr ha fun i ↦ by simp [z,i.2]
  · exact scalingTest_aux_congr hb fun i ↦ by simp [z,i.2]
  · unfold z
    split
    · exact va ⟨i,‹_›⟩
    · exact vb ⟨i,‹_›⟩

variable {P N : Ω → ℕ} {A : ∀ i, Fin (P i) → Fractions (N i)}

private theorem scalingTest_aux_begin (hs : ∀ i, E.oracle i = silent) (arg : Act E E.src)
    (h : Act E (fun i ↦ rationalRows (N i) (A i)))
    (hp : ∀ i, 0 < P i) (hn : ∀ i, 0 < N i) (hy : SP E y) : Act E y := by
  have z : Act E (fun _ ↦ .idx 0) :=
    (h.fst.pair h.fst).reg .sub .sub (fun i ↦ by simp [WithLiterals.Prim.eval])
      (fun i ↦ by simp [Prim.eval])
  have w : Act E (fun i ↦ .fractions (A i ⟨0,hp i⟩)) :=
    (h.snd.pair z).reg .get .get (fun i ↦ by simp [WithLiterals.Prim.eval,hp i])
      (fun i ↦ by simp [Prim.eval,hp i])
  exact Act.begin hs arg w hn hy

private theorem scalingTest_aux_words {s : Ω → ℕ} (hp : Time s P) (hn : Time s N)
    (A : ∀ i, Fin (P i) → Fractions (N i)) :
    Time s (fun i ↦ (rationalRows (N i) (A i)).words) := by
  have v := (hn.add hn).add (.const 1)
  have w := (v.add v).add (.const 1)
  refine (((hn.add (.const 1)).add (((hp.mul w).add hp).add (.const 1))).add (.const 1)).mono
    fun i ↦ ?_
  simp [rationalRows,Value.words,Value.fractions,Value.integerVector,Value.rats]

private theorem scalingTest_aux_empty (M : Mat ℚ p n) (hn : n = 0) :
    TotallyUnimodular (signMatrix M) ∧ Scales M 1 1 := by
  subst n
  refine ⟨?_,fun _ ↦ by simp,fun j ↦ j.elim0,fun _ j ↦ j.elim0⟩
  intro k f g _ _
  cases k with
  | zero => exact (Affine.sign_iff_abs_le _).mpr (by simp)
  | succ k => exact (g 0).elim0

private theorem scalingTest_aux_run {r : ∀ i, Fin (N i) → Fin (P i)}
    (hs : ∀ i, E.oracle i = silent) (src : E.src = fun i ↦ scalingInput (A i) (r i))
    (htime : Time E.N (fun i ↦ P i + N i))
    (hr : ∀ i, Regular.minor (scalingTest_aux_matrix (A i)) (r i) ≠ 0) :
    ∃ y, Act E y ∧ ∀ i, ScalingReply (Regular.normalize (scalingTest_aux_matrix (A i)) (r i)) (y i) := by
  let B := fun i ↦ Regular.normalize (scalingTest_aux_matrix (A i)) (r i)
  have arg : Act E (fun i ↦ scalingInput (A i) (r i)) := Act.arg E src
  refine scalingTest_aux_branch arg.fst.fst.empty ?_ ?_
  · have hz := scalingTest_aux_on arg.fst.fst (fun i ↦ N i = 0)
    refine ⟨_,(hz.bool true).pair (hz.bool false),fun i ↦ ?_⟩
    have hh := scalingTest_aux_empty (B i.val) i.property
    exact .inr ⟨hh.1,.inl ⟨i.property,hh.2,rfl⟩⟩
  let C := fun i ↦ ¬ N i = 0
  let D := E.on C
  have a : Act D (fun i ↦ scalingInput (A i.val) (r i.val)) := scalingTest_aux_on arg C
  have sa : SP D (fun i ↦ scalingInput (A i.val) (r i.val)) :=
    (Run.arg D).congr fun i ↦ congrFun src i.val
  have begin' {y} (h : SP D y) : Act D y := by
    apply scalingTest_aux_begin (fun i ↦ hs i.val)
      (scalingTest_aux_congr a (fun i ↦ (congrFun src i.val).symm)) a.fst _ _ h
    · exact fun i ↦ (r i.val ⟨0,Nat.pos_of_ne_zero i.property⟩).pos
    · exact fun i ↦ Nat.pos_of_ne_zero i.property
  have m := (scalingTest_aux_normalize sa (fun i ↦ hr i.val)).1
  have prep := begin' (sa.fst.fst.both (scalingTest_aux_sign m))
  obtain ⟨q,d,e,check⟩ := testingTotalUnimodularity
  obtain ⟨b,hb,hb'⟩ := scalingTest_aux_call prep (htime.pull Subtype.val)
    (fun i ↦ check (signMatrix (B i.val)))
  let T := fun i : {i // C i} ↦ TotallyUnimodular (signMatrix (B i.val))
  have bit : Act D (fun i ↦ .bit (decide (T i))) := by
    refine scalingTest_aux_congr hb fun i ↦ ?_
    obtain ⟨flag,hf,he⟩ := hb' i
    rw [hf]
    congr 1
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  refine scalingTest_aux_branch bit ?_ ?_
  · obtain ⟨y,hy,hy'⟩ := scalingTest_aux_solve sa (fun i ↦ hr i.val)
    exact ⟨_,scalingTest_aux_on (begin' hy) T,fun i ↦ hy' i.val i.property⟩
  have no := scalingTest_aux_on (a.fst.fst.bool false) (fun i ↦ ¬ T i)
  exact ⟨_,no.pair no,fun i ↦ .inl ⟨rfl,fun h ↦ i.property h.1⟩⟩

end

private structure scalingTest_aux_input where
  p : ℕ
  n : ℕ
  A : Fin p → Fractions n
  r : Fin n → Fin p
  hr : Regular.minor (scalingTest_aux_matrix A) r ≠ 0

/-- Lemma 12.1 (Scaling test). For any basis the TU sign pattern and positive scales
characterize regularity. A strongly polynomial test also finds the scales. -/
theorem scalingTest :
    (∀ (C : Mat ℚ p n) (r : Fin n → Fin p), (C.submatrix r id).det ≠ 0 →
      let M := Regular.normalize C r
      (Regular.RegularRows C ↔
        (TotallyUnimodular (signMatrix M) ∧ ∃ u t, Scales M u t))) ∧
    -- The algorithm finds the scales for the supplied basis when they exist and the sign is TU.
    (∃ q, ScalingTest q) := by
  refine ⟨fun C r hr ↦ (Regular.scaling_test (A := C) (r := r) hr).trans
    (scalingTest_aux_iff _),?_⟩
  let s := fun i : scalingTest_aux_input ↦ i.p + i.n
  let x := fun i : scalingTest_aux_input ↦ scalingInput i.A i.r
  have hp : Time s scalingTest_aux_input.p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time s scalingTest_aux_input.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hw : Time s (fun i ↦ (x i).words) := by
    have h := scalingTest_aux_words hp hn scalingTest_aux_input.A
    refine ((h.add (((hn.mul hp).add hn).add (.const 1))).add (.const 1)).mono fun i ↦ ?_
    simp only [x,scalingInput,Value.words]
    have le : ∑ j, ((i.r j).val + 1) ≤ ∑ _ : Fin i.n, i.p :=
      Finset.sum_le_sum fun j _ ↦ (i.r j).isLt
    simpa using le
  obtain ⟨y,hy,ok⟩ := scalingTest_aux_run (E := make s x hw) (A := scalingTest_aux_input.A)
    (r := scalingTest_aux_input.r) (fun _ ↦ rfl) rfl Small.base scalingTest_aux_input.hr
  obtain ⟨q,d,e,hq⟩ := Act.finish (N := s) (src := x) (h := hw)
    (accept := fun i ↦ ScalingReply (Regular.normalize (scalingTest_aux_matrix i.A) i.r)) hy ok
  exact ⟨q,d,e,fun p n A r hr ↦ hq ⟨p,n,A,r,hr⟩⟩

/-- The retained rational entries are already their own signs. -/
theorem unitPart_cast_sign (M : Mat ℚ p n) (i j) :
    Regular.unitPart M i j = (signMatrix (Regular.unitPart M) i j : ℚ) := by
  by_cases h : |M i j| = 1
  · have he := scalingTest_aux_abs M i j
    rw [h, one_mul] at he
    simpa [signMatrix, Regular.unitPart, h] using he
  · simp [signMatrix, Regular.unitPart, h]

/-- Claim 12.A (Block structure). In the proof of Theorem 1.6 fix a regular matrix, basis and
scales as in Lemma 12.1. Matching scale classes select disjoint rectangular blocks of T.
Each basis row stays with its unit column, and the resulting matrix T₀ is TU. -/
theorem blockStructure :
    ∀ (A : Mat ℤ p n) (r : Fin n → Fin p), Regular.RegularRows (overQ A) →
      (A.submatrix r id).det ≠ 0 →
      let M := Regular.normalize (overQ A) r
      let T := signMatrix M
      -- Each retained entry is ±1, so its sign gives the same entry over ℤ for the TU test.
      let T₀ := signMatrix (Regular.unitPart M)
      ∀ u t, Scales M u t → TotallyUnimodular T →
        (∀ i j, T₀ i j = if u i = t j then T i j else 0) ∧
        (∀ j, u (r j) = t j ∧ T₀ (r j) j = 1) ∧ TotallyUnimodular T₀ := by
  intro A r _ hd M T T₀ u t hs ht
  obtain ⟨hu,hv,he⟩ := hs
  have hblock (i j) : T₀ i j = if u i = t j then T i j else 0 := by
    apply Int.cast_injective (α := ℚ)
    dsimp only [T₀]
    rw [← unitPart_cast_sign, Regular.unit_block ht hu hv he]
    split <;> simp
  refine ⟨hblock, ?_, ?_⟩
  · intro j
    have hn : IsUnit ((overQ A).submatrix r id).det := by
      rw [isUnit_iff_ne_zero]
      change ((A.submatrix r id).map fun x ↦ (x : ℚ)).det ≠ 0
      rw [← Int.cast_det]
      exact_mod_cast hd
    have hm : M.submatrix r id = 1 := by
      unfold M Regular.normalize
      rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
      exact mul_nonsing_inv _ hn
    have hj : M (r j) j = 1 := by simpa using congrFun (congrFun hm j) j
    have htj : T (r j) j = 1 := by simp [T,signMatrix,hj]
    have hh : M (r j) j = u (r j) / t j * (T (r j) j : ℚ) := he _ _
    rw [hj,htj,Int.cast_one,mul_one] at hh
    have hscale := (div_eq_one_iff_eq (hv j).ne').mp hh.symm
    exact ⟨hscale, by rw [hblock,ite_eq_left hscale,htj]⟩
  · rw [show T₀ = Matrix.of (fun i j ↦ if u i = t j then T i j else 0) from Matrix.ext hblock]
    exact Regular.tu_blocks ht u t

/-- Claim 12.B. The rows of A retained by a mask S, in the original column space. -/
def selectedRows (A : Mat ℚ p n) (S : Finset (Fin p)) :=
  A.submatrix (Subtype.val : S → Fin p) id

/-- Claim 12.B. The retained rows have regular row matroid and the omitted rows
have rank at most k. Full column rank is required only of the answer. -/
def RegularSelection (A : Mat ℚ p n) (k : ℕ) (S : Finset (Fin p)) :=
  Regular.RegularRows (selectedRows A S) ∧ (selectedRows A Sᶜ).rank ≤ k

/-- Claim 12.B. A candidate succeeds exactly when the rows selected by S span,
their matroid is regular and the omitted rows have rank at most k. -/
def SuccessfulCandidate (A : Mat ℚ p n) (k : ℕ) (S : Finset (Fin p)) :=
  (selectedRows A S).rank = n ∧ RegularSelection A k S

/-- Appendix H, proof of Claim 12.B. Keep every row outside the span of the guess.
Restore a minimal subset of the other rows to recover full column rank. Removing
any one restored row must reduce that rank. -/
def RestoredRows (A : Mat ℚ p n) (R S : Finset (Fin p)) :=
  let span := Submodule.span ℚ (A.row '' (R : Set (Fin p)))
  (∀ i, A.row i ∉ span → i ∈ S) ∧ (selectedRows A S).rank = n ∧
    ∀ i ∈ S, A.row i ∈ span → (selectedRows A (S.erase i)).rank < n

/-- Claim 12.B. The search constructs a candidate S from an independent guess R.
One request records R and S. Run the test on the matrix and S, charging the whole
execution. Correctness is required on the candidates of this search. -/
def rowTrial (rows : Fin p → Fractions n) (k : ℕ) (test : ICode)
    (request : Value) (cost : Cost) (reply : Value) :=
  let A := Matrix.of fun i ↦ (rows i).val
  ∃ (R S : Finset (Fin p)) (ok : Bool),
    R.card ≤ k ∧ LinearIndepOn ℚ A.row (R : Set (Fin p)) ∧ RestoredRows A R S ∧
    request = .pair (.mask R) (.pair (rationalRows n rows) (.mask S)) ∧
    chargedCall test (fun _ args ↦ args = .pair (rationalRows n rows) (.mask S))
      request cost reply ∧
    reply = .pair (.bit ok) (.mask S) ∧ (ok = true ↔ SuccessfulCandidate A k S)

/-- Claim 12.B. CountedRuns separately requires the original search to finish successfully.
Here we remove the selected successful reply from the allowed trials. The deterministic
search can no longer finish, so some trial in the original run used this reply. -/
def UsedReply (search : ICode) (input : Value) (call : Value → Cost → Value → Prop)
    (answer : Value) :=
  ¬IWithRequests (fun x t y ↦ call x t y ∧ y ≠ answer) search input (fun _ _ ↦ True)

section
open Finset Greedy

/-- Keep the original row labels while changing the set on which the TU
witness must agree with the given representation. -/
private def findingRegularSubmatrix_aux_on (A : Mat ℚ p n) (S : Finset (Fin p)) :=
  ∃ (q : ℕ) (W : Mat ℤ p q), TotallyUnimodular W ∧
    ∀ X ⊆ (S : Set (Fin p)), LinearIndepOn ℚ A X ↔ LinearIndepOn ℚ (overQ W) X

private theorem findingRegularSubmatrix_aux_image {ι : Type} (f : ι → Fin p)
    (hf : Function.Injective f) (A : Mat ℚ p n) (X : Set ι) :
    LinearIndepOn ℚ (A.submatrix f id).row X ↔ LinearIndepOn ℚ A (f '' X) :=
  linearIndependent_equiv' (Equiv.Set.imageOfInjOn _ _ hf.injOn) rfl

private theorem findingRegularSubmatrix_aux_restrict {ι : Type} (f : ι → Fin p)
    (hf : Function.Injective f) (A : Mat ℚ p n) (S : Finset (Fin p))
    (h : Set.range f = (S : Set (Fin p))) :
    Regular.RegularRows (A.submatrix f id) ↔ findingRegularSubmatrix_aux_on A S := by
  constructor
  · rintro ⟨q,T,ht,he⟩
    cases isEmpty_or_nonempty ι with
    | inl hi =>
      refine ⟨0,0,Matrix.emptyCols_isTotallyUnimodular _,fun X hX ↦ ?_⟩
      rw [← h,Set.range_eq_empty] at hX
      rw [Set.eq_empty_of_subset_empty hX]
      exact iff_of_true (linearIndepOn_empty _ _) (linearIndepOn_empty _ _)
    | inr hi =>
      let g := Function.invFun f
      let W := T.submatrix g id
      refine ⟨q,W,ht.submatrix _ _,fun X hX ↦ ?_⟩
      have hx : f '' (f ⁻¹' X) = X := Set.image_preimage_eq_of_subset (h ▸ hX)
      have hw : (overQ W).submatrix f id = overQ T := by
        ext i j
        simp [W,g,overQ,Function.leftInverse_invFun hf i]
      rw [← hx,← findingRegularSubmatrix_aux_image f hf A,
        ← findingRegularSubmatrix_aux_image f hf (overQ W),hw]
      exact he _
  rintro ⟨q,W,ht,he⟩
  refine ⟨q,W.submatrix f id,ht.submatrix _ _,fun X ↦ ?_⟩
  exact (findingRegularSubmatrix_aux_image f hf A X).trans
    ((he _ (h ▸ Set.image_subset_range f X)).trans
      (findingRegularSubmatrix_aux_image f hf (overQ W) X).symm)

private theorem findingRegularSubmatrix_aux_reg (A : Mat ℚ p n) (S : Finset (Fin p)) :
    Regular.RegularRows (selectedRows A S) ↔ findingRegularSubmatrix_aux_on A S :=
  findingRegularSubmatrix_aux_restrict Subtype.val Subtype.val_injective A S Subtype.range_coe

private theorem findingRegularSubmatrix_aux_rank {ι : Type} [Finite ι] (f : ι → Fin p)
    (A : Mat ℚ p n) (S : Finset (Fin p)) (h : Set.range f = (S : Set (Fin p))) :
    (A.submatrix f id).rank = Module.finrank ℚ (Greedy.span A S) := by
  have eq : Set.range (A.submatrix f id).row = A '' (S : Set (Fin p)) := by
    rw [← h]
    exact Set.range_comp A f
  rw [rank_eq_finrank_span_row,eq]
  rfl

private theorem findingRegularSubmatrix_aux_dim (A : Mat ℚ p n) (S : Finset (Fin p)) :
    (selectedRows A S).rank = Module.finrank ℚ (Greedy.span A S) :=
  findingRegularSubmatrix_aux_rank Subtype.val A S Subtype.range_coe

private theorem findingRegularSubmatrix_aux_card (A : Mat ℚ p n) (S : Finset (Fin p))
    (hi : LinearIndepOn ℚ A (S : Set (Fin p))) :
    Module.finrank ℚ (Greedy.span A S) = S.card := by
  unfold Greedy.span
  erw [finrank_span_set_eq_ncard hi.id_image,hi.injOn.ncard_image]
  simp

variable {S : Finset (Fin p)} {A : Mat ℚ p n} {i : Fin p}

private theorem findingRegularSubmatrix_aux_remove {X : Set (Fin p)} (h : A i ∉ Greedy.span A S)
    (hX : X ⊆ (insert i S : Finset (Fin p))) :
    LinearIndepOn ℚ A X ↔ LinearIndepOn ℚ A (X \ {i}) := by
  rw [Finset.coe_insert] at hX
  have hh := Set.sdiff_singleton_subset_iff.mpr hX
  refine ⟨fun hi ↦ hi.mono Set.sdiff_subset, fun hi ↦ ?_⟩
  apply LinearIndepOn.mono _ (show X ⊆ insert i (X \ {i}) by simp)
  exact hi.insert (fun hm ↦ h (Submodule.span_mono (Set.image_mono hh) hm))

/-- A restored independent row is represented by adjoining its unit column. -/
private theorem findingRegularSubmatrix_aux_adjoin (hs : findingRegularSubmatrix_aux_on A S)
    (h : A i ∉ Greedy.span A S) : findingRegularSubmatrix_aux_on A (insert i S) := by
  have hi : i ∉ S := fun hm ↦ h (subset_span A hm)
  obtain ⟨q,W,ht,he⟩ := hs
  let V : Mat ℤ p (q+1) := (W.fromCols (1 : Mat ℤ p p)).submatrix id (Fin.cons (Sum.inr i) Sum.inl)
  have outside : overQ V i ∉ Greedy.span (overQ V) S := by
    let f : Vec ℚ (q+1) →ₗ[ℚ] ℚ := LinearMap.proj (φ := fun _ ↦ ℚ) 0
    have hh : Greedy.span (overQ V) S ≤ f.ker := by
      apply Greedy.span_le
      intro j hj
      have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
      rw [LinearMap.mem_ker]
      simp [f,overQ,V,hji]
    intro hm
    have hz := LinearMap.mem_ker.mp (hh hm)
    simp [f,overQ,V] at hz
  have old {X : Set (Fin p)} (hX : X ⊆ (S : Set (Fin p))) :
      LinearIndepOn ℚ (overQ V) X ↔ LinearIndepOn ℚ (overQ W) X := by
    constructor
    · intro hh
      let f : Vec ℚ q →ₗ[ℚ] Vec ℚ (q+1) :=
        LinearMap.pi (Fin.cons (0 : Vec ℚ q →ₗ[ℚ] ℚ)
          (fun j : Fin q ↦ LinearMap.proj (φ := fun _ ↦ ℚ) j))
      apply LinearIndepOn.of_comp f
      apply hh.congr
      intro j hj
      have hji : j ≠ i := fun e ↦ hi (e ▸ hX hj)
      ext k
      change _ = f (overQ W j) k
      cases k using Fin.cases <;> simp [f,overQ,V,hji]
    intro hh
    apply LinearIndepOn.of_comp (LinearMap.funLeft ℚ ℚ (Fin.succ : Fin q → Fin (q+1)))
    apply hh.congr
    intro j _
    ext k
    change _ = overQ V j k.succ
    simp [overQ,V]
  refine ⟨_,V,ht.fromCols_one.submatrix _ _,fun X hX ↦ ?_⟩
  have hx : X \ {i} ⊆ (S : Set (Fin p)) := Set.sdiff_singleton_subset_iff.mpr
    (by simpa only [Finset.coe_insert] using hX)
  exact (findingRegularSubmatrix_aux_remove h hX).trans ((he _ hx).trans
    ((old hx).symm.trans (findingRegularSubmatrix_aux_remove outside hX).symm))

private theorem findingRegularSubmatrix_aux_restore {T : Finset (Fin p)}
    (hs : findingRegularSubmatrix_aux_on A S) (ht : T ⊆ Greedy.extend A S) :
    findingRegularSubmatrix_aux_on A (S ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert i T hi ih =>
    have ht' := insert_subset_iff.mp ht
    have hr := ih ht'.2
    rw [union_insert]
    by_cases hm : i ∈ S
    · rw [insert_eq_of_mem (mem_union_left _ hm)]
      exact hr
    apply findingRegularSubmatrix_aux_adjoin hr
    apply mt _ (extend_nonmem A S ht'.1 hm)
    have he : S ∪ T ⊆ S ∪ (Greedy.extend A S).erase i := by
      refine union_subset_union (Finset.Subset.refl _) (fun j hj ↦ ?_)
      exact mem_erase.mpr ⟨fun e ↦ hi (e ▸ hj), ht'.2 hj⟩
    exact fun h ↦ Greedy.span_mono A he h

private def findingRegularSubmatrix_aux_keep (A : Mat ℚ p n) (R : Finset (Fin p)) :=
  univ.filter fun i ↦ A i ∉ Greedy.span A R

private def findingRegularSubmatrix_aux_result (A : Mat ℚ p n) (R : Finset (Fin p)) :=
  let K := findingRegularSubmatrix_aux_keep A R
  K ∪ Greedy.extend A K

private theorem findingRegularSubmatrix_aux_restored (ha : A.rank = n) (R : Finset (Fin p)) :
    RestoredRows A R (findingRegularSubmatrix_aux_result A R) := by
  let K := findingRegularSubmatrix_aux_keep A R
  let T := Greedy.extend A K
  have hk (i) : i ∈ K ↔ A i ∉ Greedy.span A R := by simp [K,findingRegularSubmatrix_aux_keep]
  have ht := extend_spec A K
  have full : (selectedRows A (K ∪ T)).rank = n := by
    refine le_antisymm ((rank_submatrix_le A _ _).trans_eq ha) ?_
    rw [findingRegularSubmatrix_aux_dim]
    refine ((findingRegularSubmatrix_aux_card A _ ht.2.1).trans (ht.2.2.trans ha)).symm.trans_le ?_
    exact Submodule.finrank_mono (Greedy.span_mono A subset_union_right)
  refine ⟨fun i hi ↦ mem_union_left _ ((hk i).mpr hi),full,fun i hi hm ↦ ?_⟩
  have hn : i ∉ K := fun h ↦ (hk i).mp h hm
  have hni := extend_nonmem A K ((mem_union.mp hi).resolve_left hn) hn
  have hle : (K ∪ T).erase i ⊆ K ∪ T.erase i := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    exact (mem_union.mp h).imp_right (fun h' ↦ mem_erase.mpr ⟨ne,h'⟩) |>.elim
      (mem_union_left _) (mem_union_right _)
  change (selectedRows A ((K ∪ T).erase i)).rank < n
  refine lt_of_lt_of_eq ?_ full
  rw [findingRegularSubmatrix_aux_dim,findingRegularSubmatrix_aux_dim]
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (Greedy.span_mono A (erase_subset _ _))
    (fun h ↦ hni (Greedy.span_mono A hle (h (subset_span A hi))))

private theorem findingRegularSubmatrix_aux_omitted {R : Finset (Fin p)} {k : ℕ}
    (hr : R.card ≤ k) (hi : LinearIndepOn ℚ A (R : Set (Fin p))) (hs : RestoredRows A R S) :
    (selectedRows A Sᶜ).rank ≤ k := by
  rw [findingRegularSubmatrix_aux_dim]
  refine (Submodule.finrank_mono (show Greedy.span A Sᶜ ≤ Greedy.span A R from ?_)).trans
    ((findingRegularSubmatrix_aux_card A R hi).trans_le hr)
  exact Greedy.span_le A fun i hm ↦ by_contra fun h ↦ (mem_compl.mp hm) (hs.1 i h)

private theorem findingRegularSubmatrix_aux_good {k : ℕ}
    (ha : A.rank = n) (hs : RegularSelection A k S) :
    let R := basis A Sᶜ
    R.card ≤ k ∧ SuccessfulCandidate A k (findingRegularSubmatrix_aux_result A R) := by
  intro R
  obtain ⟨_,hi,he⟩ := basis_spec A Sᶜ
  have hc : R.card ≤ k := by
    rw [← findingRegularSubmatrix_aux_card A _ hi,he,← findingRegularSubmatrix_aux_dim]
    exact hs.2
  have rest := findingRegularSubmatrix_aux_restored ha R
  refine ⟨hc,rest.2.1,?_,findingRegularSubmatrix_aux_omitted hc hi rest⟩
  apply (findingRegularSubmatrix_aux_reg _ _).mpr
  apply findingRegularSubmatrix_aux_restore _ (Finset.Subset.refl _)
  have hsub : findingRegularSubmatrix_aux_keep A R ⊆ S := by
    intro i hm
    have hn := (mem_filter.mp hm).2
    by_contra h
    exact hn (he.symm ▸ subset_span A (mem_compl.mpr h))
  obtain ⟨q,W,ht,hw⟩ := (findingRegularSubmatrix_aux_reg _ _).mp hs.1
  exact ⟨q,W,ht,fun X hX ↦ hw X (hX.trans hsub)⟩

end

private structure findingRegularSubmatrix_aux_trial (k : ℕ) where
  p : ℕ
  n : ℕ
  rows : Fin p → Fractions n
  S : Finset (Fin p)
  full : (selectedRows (scalingTest_aux_matrix rows) S).rank = n
  omitted : (selectedRows (scalingTest_aux_matrix rows) Sᶜ).rank ≤ k
  empty : n = 0 → S = ∅

private def findingRegularSubmatrix_aux_args (rows : Fin p → Fractions n) (S : Finset (Fin p)) :=
  Value.pair (rationalRows n rows) (.mask S)

private def findingRegularSubmatrix_aux_reply (rows : Fin p → Fractions n) (k : ℕ)
    (S : Finset (Fin p)) :=
  Value.pair (.bit (decide (SuccessfulCandidate (scalingTest_aux_matrix rows) k S))) (.mask S)

private theorem findingRegularSubmatrix_aux_flag (C : Mat ℚ p n) (r : Fin n → Fin p)
    (hr : Regular.minor C r ≠ 0) {out : Value}
    (ho : ScalingReply (Regular.normalize C r) out) :
    ∃ z, out = .pair (.bit (decide (Regular.RegularRows C))) z := by
  have h := (scalingTest (p := p) (n := n)).1 C r hr
  rcases ho with ⟨he,hn⟩|⟨ht,⟨_,hs,he⟩|⟨u,t,hs,he⟩⟩
  · rw [decide_eq_false (mt h.mp hn)]
    exact ⟨_,he⟩
  · rw [decide_eq_true (h.mpr ⟨ht,_,_,hs⟩)]
    exact ⟨_,he⟩
  · rw [decide_eq_true (h.mpr ⟨ht,_,_,hs⟩)]
    exact ⟨_,he⟩

/-- Compact the selected rows in increasing order and run the scaling test
on a greedy basis of the compact matrix. -/
private theorem findingRegularSubmatrix_aux_test (k : ℕ) :
    ∃ (q : ICode) (d e : ℕ), ∀ i : findingRegularSubmatrix_aux_trial k,
      Runs q d e (i.p+i.n) (findingRegularSubmatrix_aux_args i.rows i.S)
        (fun out ↦ out = findingRegularSubmatrix_aux_reply i.rows k i.S) := by
  let I := findingRegularSubmatrix_aux_trial k
  let s := fun i : I ↦ i.p + i.n
  let x := fun i : I ↦ findingRegularSubmatrix_aux_args i.rows i.S
  let A := fun i : I ↦ scalingTest_aux_matrix i.rows
  let f := fun i : I ↦ i.S.orderEmbOfFin rfl
  let B := fun i : I ↦ Greedy.selectedRows (A i) i.S
  let rows := fun i : I ↦ i.rows ∘ f i
  have rank (i : I) : (B i).rank = i.n :=
    (findingRegularSubmatrix_aux_rank (f i) (A i) i.S (Finset.range_orderEmbOfFin _ _)).trans
      ((findingRegularSubmatrix_aux_dim _ _).symm.trans i.full)
  let r := fun i : I ↦ Greedy.order (B i) ∅ (rank i)
  have hr (i : I) : Regular.minor (B i) (r i) ≠ 0 :=
    Regular.minor_ne_iff.mpr (Greedy.order_spec (B i) ∅ (rank i)).2
  have hp : Time s (fun i ↦ i.p) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time s (fun i ↦ i.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hw : Time s (fun i ↦ (x i).words) := by
    have h := scalingTest_aux_words hp hn (fun i ↦ i.rows)
    refine ((h.add ((hp.add hp).add (.const 1))).add (.const 1)).mono fun i ↦ ?_
    simp only [x,findingRegularSubmatrix_aux_args,Value.words,Value.mask_words,le_refl]
  let E := make s x hw
  have arg : Act E x := Act.arg E rfl
  have prep : Act E (fun i ↦ scalingInput (rows i) (r i)) := by
    apply arg.fst.fst.byZero
    · have hz := scalingTest_aux_on arg.fst.fst (fun i ↦ i.n = 0)
      have v := Resign.zeros hz
      refine scalingTest_aux_congr ((hz.pair v).pair v) fun i ↦ ?_
      have h : i.val.n = i.val.S.card := by rw [i.val.empty i.property,Finset.card_empty,i.property]
      unfold scalingInput rationalRows
      exact congrArg₂ Value.pair (congrArg (Value.pair _) (Value.vec_eq h fun j _ _ ↦
        False.elim (by have := j.isLt; have := i.property; omega)))
        (Value.vec_eq rfl fun j _ _ ↦ False.elim (by have := j.isLt; have := i.property; omega))
    let D := E.on fun i ↦ ¬ i.n = 0
    have a : Act D (fun i ↦ x i.val) := Act.arg D rfl
    have pos (i : {i : I // ¬ i.n = 0}) : 0 < i.val.p := by
      have h := (i.val.full.symm.trans_le (rank_submatrix_le _ _ _)).trans
        (rank_le_card_height (A i.val))
      rw [Fintype.card_fin] at h
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero i.property) h
    apply scalingTest_aux_begin (E := D) (fun _ ↦ rfl) a a.fst pos (fun i ↦ Nat.pos_of_ne_zero i.2)
    have ha : SP D (fun i ↦ x i.val) := Run.arg _
    have hf := ha.snd.orderedIndices (r := fun i ↦ i.val.S.card) (fun _ ↦ rfl)
    have hb : SP D (fun i ↦ .mat (B i.val)) := (scalingTest_aux_read ha.fst).pickRows hf
    have hrows : SP D (fun i ↦ rationalRows i.val.n (rows i.val)) := by
      refine ha.fst.fst.both (hf.len.vec fun _ l hj ↦ ?_)
      exact (ha.fst.snd.pull l).get (i := fun j ↦ f j.1.val j.2) ((hf.pull l).indexAt hj)
    exact hrows.both (hb.greedyOrder hb.len.empty (fun i ↦ rank i.val))
  obtain ⟨q,d,e,hq⟩ := (scalingTest (p := 0) (n := 0)).2
  have tc : Time s (fun i : I ↦ i.S.card) :=
    hp.mono fun i ↦ by simpa using Finset.card_le_univ i.S
  have ts : Time E.N (fun i ↦ i.S.card + i.n) := tc.add hn
  obtain ⟨out,run,ok⟩ := scalingTest_aux_call prep ts
    (fun i ↦ hq _ _ (rows i) (r i) (hr i))
  have resp : Act E (fun i ↦ findingRegularSubmatrix_aux_reply i.rows k i.S) := by
    choose z hz using fun i ↦ findingRegularSubmatrix_aux_flag (B i) (r i) (hr i) (ok i)
    have bit := (scalingTest_aux_congr run hz).fst
    refine scalingTest_aux_congr (bit.pair arg.snd) fun i ↦ ?_
    have he : Regular.RegularRows (B i) ↔ SuccessfulCandidate (A i) k i.S := by
      rw [SuccessfulCandidate,RegularSelection,and_iff_right i.full,and_iff_left i.omitted,
        findingRegularSubmatrix_aux_reg]
      exact findingRegularSubmatrix_aux_restrict (f i) (f i).injective _ _
        (Finset.range_orderEmbOfFin _ _)
    simp only [findingRegularSubmatrix_aux_reply,he,A]
  exact Act.finish (N := s) (src := x) (h := hw) resp (fun _ ↦ rfl)

private def findingRegularSubmatrix_aux_request (rows : Fin p → Fractions n)
    (R S : Finset (Fin p)) :=
  Value.pair (.mask R) (findingRegularSubmatrix_aux_args rows S)

private def findingRegularSubmatrix_aux_valid (A : Mat ℚ p n) (k : ℕ)
    (R S : Finset (Fin p)) :=
  R.card ≤ k ∧ LinearIndepOn ℚ A (R : Set (Fin p)) ∧ RestoredRows A R S

private def findingRegularSubmatrix_aux_spec (k : ℕ) (q : ICode) (d e : ℕ) :=
  ∀ i : findingRegularSubmatrix_aux_trial k,
    Runs q d e (i.p+i.n) (findingRegularSubmatrix_aux_args i.rows i.S)
      (fun out ↦ out = findingRegularSubmatrix_aux_reply i.rows k i.S)

section
variable {k d e : ℕ} {q : ICode} {Ω : Type} {P N : Ω → ℕ}
    {rows : ∀ i, Fin (P i) → Fractions (N i)}
    {R S : ∀ i, Finset (Fin (P i))}

/-- Exact cost and unique reply of one admissible request. -/
private theorem findingRegularSubmatrix_aux_one
    (test : findingRegularSubmatrix_aux_spec k q d e)
    (valid : ∀ i, findingRegularSubmatrix_aux_valid (scalingTest_aux_matrix (rows i)) k (R i) (S i)) :
    let input := fun i ↦ rationalRows (N i) (rows i)
    let req := fun i ↦ findingRegularSubmatrix_aux_request (rows i) (R i) (S i)
    let ans := fun i ↦ findingRegularSubmatrix_aux_reply (rows i) k (S i)
    let s := fun i ↦ P i + N i
    ∃ t : Ω → Cost, Time s (fun i ↦ (t i).time) ∧
      Machine.Small s (fun i B ↦ (input i).width ≤ B) (fun i ↦ (t i).bits) ∧
      ∀ i, (t i).calls = 1 ∧ ∀ a y, rowTrial (rows i) k q (req i) a y ↔ a = t i ∧ y = ans i := by
  intro input req ans s
  have empty (i) (hn : N i = 0) : S i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have h := (valid i).2.2.2.2 j hj
    have hz : (scalingTest_aux_matrix (rows i)).row j = 0 := by
      funext l
      exact False.elim (by have := l.isLt;omega)
    have h' := h (hz.symm ▸ Submodule.zero_mem _)
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq h' hn)
  let I : Ω → findingRegularSubmatrix_aux_trial k := fun i ↦
    ⟨P i,N i,rows i,S i,(valid i).2.2.2.1,
      findingRegularSubmatrix_aux_omitted (valid i).1 (valid i).2.1 (valid i).2.2,empty i⟩
  have run (i) : ∃ a, IExec q (findingRegularSubmatrix_aux_args (rows i) (S i)) a (ans i) ∧
      a.calls = 0 ∧ a.time ≤ (s i + 2)^d ∧ a.bits ≤ (s i + (input i).width + 2)^e := by
    obtain ⟨a,_,he,hc,ht,hb,rfl⟩ := test (I i)
    refine ⟨a,he,hc,by simpa [s,I] using ht,?_⟩
    simpa [I,findingRegularSubmatrix_aux_args,Value.width,input,s] using hb
  choose b he hc ht hb using run
  let t := fun i ↦ Cost.join (.answer (req i) (ans i)) (b i)
  have hp : Time s P := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time s N := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hmask := (hp.add hp).add (.const 1)
  have hrow := scalingTest_aux_words hp hn rows
  have hw := (hmask.add ((hrow.add hmask).add (.const 1))).add (.const 1)
  have ha := ((Small.const 1).add hmask).add (.const 1)
  refine ⟨t,?_,?_,fun i ↦ ⟨by simp [t,Cost.join,Cost.answer,hc],?_⟩⟩
  · have time : Time s (fun i ↦ (b i).time) := ⟨d,fun i _ _ ↦ (ht i).trans
      (Nat.pow_le_pow_left (by omega) _)⟩
    refine (((((hw.add ha).add (.const 1)).pow 2).add time).add (.const 1)).mono fun i ↦ ?_
    simp [t,req,ans,findingRegularSubmatrix_aux_request,findingRegularSubmatrix_aux_reply,
      findingRegularSubmatrix_aux_args,Cost.join,Cost.answer,Cost.step,Value.words]
  · have bits : Machine.Small s (fun i B ↦ (input i).width ≤ B) (fun i ↦ (b i).bits) :=
      ⟨e,fun i B h ↦ (hb i).trans (Nat.pow_le_pow_left (by omega) _)⟩
    have width : Machine.Small s (fun i B ↦ (input i).width ≤ B) (fun i ↦ (input i).width) :=
      Small.budget fun _ _ h ↦ h
    refine (width.max bits).mono fun i ↦ ?_
    simp [t,input,req,ans,findingRegularSubmatrix_aux_request,findingRegularSubmatrix_aux_reply,
      findingRegularSubmatrix_aux_args,Cost.join,Cost.answer,Cost.step,Value.width]
  intro a y
  constructor
  · rintro ⟨R',S',ok,_,_,_,hreq,⟨x,b',hx,he',_,ha'⟩,_⟩
    have hs : S i = S' := Value.mask_injective (Value.pair.inj (Value.pair.inj hreq).2).2
    subst S'
    subst x
    obtain ⟨eq,rfl⟩ := RequestBatch.unique (he i) he'
    exact ⟨by rw [ha',← eq],rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨R i,S i,decide (SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k (S i)),
    (valid i).1,(valid i).2.1,(valid i).2.2,rfl,⟨_,_,rfl,he i,hc i,rfl⟩,rfl,decide_eq_true_iff⟩

end

private theorem findingRegularSubmatrix_aux_cost_bounds {Ω : Type} {s m : Ω → ℕ}
    {B : Ω → ℕ → Prop} {r : ∀ i, Fin (m i) → Value} {t : ∀ i, Fin (m i) → Cost}
    (hm : Time s m)
    (h : Seed.Integral.Fits s B (fun i ↦ .vec (m i) (r i)))
    (ht : Time (fun i : Steps m ↦ s i.1) (fun i ↦ (t i.1 i.2).time))
    (hb : Machine.Small (fun i : Steps m ↦ s i.1) (fun i ↦ B i.1) (fun i ↦ (t i.1 i.2).bits)) :
    Time s (fun i ↦ (RequestBatch.cost (r i) (t i)).time) ∧
    Machine.Small s B (fun i ↦ (RequestBatch.cost (r i) (t i)).bits) := by
  let x := fun i ↦ Value.vec (m i) (r i)
  have hi : Time (fun i : Steps m ↦ s i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hm.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have hw := h.1.pull (Sigma.fst : Steps m → Ω)
  have hx := h.2.pull (Sigma.fst : Steps m → Ω)
  have hv : Time (fun i : Steps m ↦ s i.1) (fun i ↦ (r i.1 i.2).words) := by
    refine hw.mono fun i ↦ ?_
    have hh := Finset.single_le_sum (f := fun j ↦ (r i.1 j).words)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.2)
    simp only [Value.words]
    omega
  have hk : Machine.Small (fun i : Steps m ↦ s i.1) (fun i ↦ B i.1)
      (fun i ↦ (r i.1 i.2).width) :=
    hx.mono fun i ↦ Finset.le_sup (f := fun j ↦ (r i.1 j).width) (Finset.mem_univ i.2)
  let u := fun i (j : Fin (m i)) ↦
    Cost.join (.step (.pair (x i) (.idx j.val)) (r i j)) (t i j)
  have total := Small.sum (n := m) (f := fun i j ↦ (u i j).time)
    (((((((hw.add hi).add (.const 1)).add hv).add (.const 1)).pow 2).add ht).add (.const 1)) hm
  have width := Small.sup (n := m) (f := fun i j ↦ (u i j).bits)
    (((hx.max (.const 0)).max hk).max hb)
  have cost := (((h.1.add (hm.add (.const 1))).add (.const 1)).pow 2)
  exact ⟨(cost.add (total.add ((hm.add (.const 1)).pow 2))).add (.const 1),
    (h.2.max (.const 0)).max width⟩

section
variable {Ω : Type} {P N : Ω → ℕ} {rows : ∀ i, Fin (P i) → Fractions (N i)}
    {k d e : ℕ} {q : ICode}

private def findingRegularSubmatrix_aux_search (rows : ∀ i, Fin (P i) → Fractions (N i))
    (k : ℕ) (q : ICode) :=
  let s := fun i ↦ P i + N i
  let x := fun i ↦ rationalRows (N i) (rows i)
  ∃ (search : ICode) (a : Ω → Cost), Time s (fun i ↦ (a i).time) ∧
    Machine.Small s (fun i B ↦ (x i).width ≤ B) (fun i ↦ (a i).bits) ∧
    ∀ i, ∃ out, (∀ post, IWithRequests (rowTrial (rows i) k q) search (x i) post ↔
        post (a i) out) ∧ (a i).calls ≤ (P i+1)^k ∧
      (∃ S, out = .pair (.bit true) (.mask S) ∧
        SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k S) ∧
      UsedReply search (x i) (rowTrial (rows i) k q) out

private theorem findingRegularSubmatrix_aux_input_words (rows : ∀ i, Fin (P i) → Fractions (N i)) :
    Time (fun i ↦ P i + N i) (fun i ↦ (rationalRows (N i) (rows i)).words) :=
  scalingTest_aux_words (Small.base.mono fun _ ↦ Nat.le_add_right ..)
    (Small.base.mono fun _ ↦ Nat.le_add_left ..) rows

/-- With no columns the empty guess and empty selection suffice. The
single request still runs the test, including for an empty row array. -/
private theorem findingRegularSubmatrix_aux_zero
    (test : findingRegularSubmatrix_aux_spec k q d e)
    (hn : ∀ i, N i = 0) :
    findingRegularSubmatrix_aux_search rows k q := by
  have hz (i) : (scalingTest_aux_matrix (rows i)).rank = N i :=
    le_antisymm (by simpa using (scalingTest_aux_matrix (rows i)).rank_le_card_width)
      ((hn i).trans_le (Nat.zero_le _))
  let r := fun i ↦ (∅ : Finset (Fin (P i)))
  have valid (i) : findingRegularSubmatrix_aux_valid (scalingTest_aux_matrix (rows i)) k (r i) (r i) := by
    refine ⟨by simp [r],?_,?_,?_,by simp [r]⟩
    · rw [show (r i : Set (Fin (P i))) = ∅ by simp [r]]
      exact linearIndepOn_empty _ _
    · intro j hj
      apply False.elim ∘ hj
      have zero : (scalingTest_aux_matrix (rows i)).row j = 0 := by
        funext l
        exact False.elim (by have := l.isLt;have := hn i;omega)
      rw [zero]; exact Submodule.zero_mem _
    · exact le_antisymm ((rank_submatrix_le _ _ _).trans_eq (hz i))
        ((hn i).trans_le (Nat.zero_le _))
  have good (i) : SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k (r i) := by
    obtain ⟨hc,hi,hr⟩ := valid i
    refine ⟨hr.2.1,?_,findingRegularSubmatrix_aux_omitted hc hi hr⟩
    apply (findingRegularSubmatrix_aux_reg _ _).mpr
    refine ⟨0,0,Matrix.emptyCols_isTotallyUnimodular _,fun X hx ↦ ?_⟩
    have h : X = ∅ := Set.eq_empty_of_subset_empty (by simpa [r] using hx)
    rw [h]
    exact iff_of_true (linearIndepOn_empty _ _) (linearIndepOn_empty _ _)
  let x := fun i ↦ rationalRows (N i) (rows i)
  let E := make (fun i ↦ P i + N i) x (findingRegularSubmatrix_aux_input_words rows)
  have arg : Act E x := Act.arg E rfl
  have mask : Act E (fun i ↦ .mask (r i)) :=
    scalingTest_aux_congr (Resign.zeros arg.snd.len) fun i ↦ by simp [Value.mask,r]
  obtain ⟨prog,a,he,ht,hb⟩ := mask.pair (arg.pair mask)
  change ∀ i, IExec prog (rationalRows (N i) (rows i)) (a i)
    (findingRegularSubmatrix_aux_request (rows i) (r i) (r i)) at he
  obtain ⟨t,tt,tb,h⟩ := findingRegularSubmatrix_aux_one test valid
  refine ⟨.comp prog (.rational .ask),fun i ↦ (a i).join (t i),(ht.add tt).add (.const 1),
    hb.max tb,fun i ↦ ⟨findingRegularSubmatrix_aux_reply (rows i) k (r i),?_,?_,?_,?_⟩⟩
  · intro post
    rw [IWithRequests,RunSpec.comp,RequestBatch.iexec (he i),IWithRequests]
    exact (RequestBatch.ask (P := True)
      (fun a y ↦ ((h i).2 a y).trans (and_iff_left trivial).symm) _).trans (and_iff_right trivial)
  · simp only [Cost.join,(Seed.Integral.noCalls (he i)).1,(h i).1,zero_add]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  · exact ⟨_,by simp only [findingRegularSubmatrix_aux_reply,decide_eq_true (good i)],good i⟩
  · intro use
    rw [IWithRequests,RunSpec.comp,RequestBatch.iexec (he i),
      IWithRequests,WithRequests] at use
    obtain ⟨a,y,hy,hne⟩ := use.1
    exact hne (((h i).2 a y).mp hy).2

/-- Every padded word has a trial. Dependent guesses repeat the empty
guess so the list length stays fixed and every submitted guess is independent. -/
private def findingRegularSubmatrix_aux_guess (A : Mat ℚ p n) (S : Finset (Fin p)) :=
  if Greedy.independent A S then S else ∅

private theorem findingRegularSubmatrix_aux_prepare {E : Env Ω}
    (h : SP E (fun i ↦ rationalRows (N i) (rows i))) (k : ℕ) :
    let L := fun i ↦ choices (List.finRange (P i)) k
    let A := fun i ↦ scalingTest_aux_matrix (rows i)
    let R := fun i j ↦ findingRegularSubmatrix_aux_guess (A i) ((L i).get j)
    SP E (fun i ↦ .vec (L i).length fun j ↦ findingRegularSubmatrix_aux_request (rows i) (R i j)
      (findingRegularSubmatrix_aux_result (A i) (R i j))) := by
  intro L A R
  have hm := scalingTest_aux_read h
  have hp := hm.len
  have hl : SP E (fun i ↦ .list Value.mask (L i)) :=
    hp.choicesList (Run.const E k) ((hp.idx_time.add (.const 1)).pow k)
  refine hl.len.vec fun D l hj ↦ ?_
  have g := (hl.pull l).listGet (i := Sigma.snd) hj
  have a := hm.pull l
  have hr : SP D (fun i ↦ .mask (R i.1 i.2)) :=
    ((a.rowIndependent g).holds.ite g a.len.empty).congr fun _ ↦ by
      unfold R findingRegularSubmatrix_aux_guess
      split <;> rfl
  have hk : SP D (fun i ↦ .mask (findingRegularSubmatrix_aux_keep (A i.1) (R i.1 i.2))) := by
    refine a.len.mask fun _ t hi ↦ ?_
    have test := (((hr.pull t).mem hi).neg.conj
      ((a.pull t).rowIndependent ((hr.pull t).insert hi)).holds)
    refine test.iff fun i ↦ ?_
    have hri : LinearIndepOn ℚ (A i.1.1) (R i.1.1 i.1.2 : Set (Fin (P i.1.1))) := by
      unfold R findingRegularSubmatrix_aux_guess
      split
      · exact (Greedy.test ..).mp ‹_›
      rw [Finset.coe_empty]
      exact linearIndepOn_empty _ _
    simpa only [findingRegularSubmatrix_aux_keep,Finset.mem_filter,Finset.mem_univ,true_and]
      using (Greedy.insert_test (A i.1.1) (i := i.2) hri)
  exact hr.both ((h.pull l).both (hk.union (a.greedyExtend hk)))

end

section
variable {Ω : Type} {P N m : Ω → ℕ} {rows : ∀ i, Fin (P i) → Fractions (N i)}
    {k d e : ℕ} {q : ICode}
    {R S : ∀ i, Fin (m i) → Finset (Fin (P i))}

private theorem findingRegularSubmatrix_aux_select
    (hp : ∀ i, 0 < P i) (hn : ∀ i, 0 < N i)
    (good : ∀ i, ∃ j, SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k (S i j))
    (hm : Time (fun i ↦ P i + N i) m) :
    let x := fun i ↦ rationalRows (N i) (rows i)
    let v := fun i ↦ Value.vec (m i) fun j ↦ findingRegularSubmatrix_aux_reply (rows i) k (S i j)
    let s := fun i ↦ P i + N i
    let B := fun i b ↦ (x i).width ≤ b
    Seed.Integral.Fits s B v ∧
    ∃ finish, Seed.Integral.Runs s B (fun i ↦ .pair (x i) (v i)) finish
      (fun i ↦ findingRegularSubmatrix_aux_reply (rows i) k (S i (Machine.pick (good i)))) := by
  intro x v s B
  have hp' : Time s P := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have words : Time s (fun i ↦ (v i).words) := by
    have hw := ((Small.const 1).add ((hp'.add hp').add (.const 1))).add (.const 1)
    refine (((hm.mul hw).add hm).add (.const 1)).mono fun i ↦ ?_
    simp [v,findingRegularSubmatrix_aux_reply,Value.words]
  have width : Machine.Small s B (fun i ↦ (v i).width) := by
    refine (Small.const 0).mono fun i ↦ ?_
    simp [v,findingRegularSubmatrix_aux_reply,Value.width]
  have hw := findingRegularSubmatrix_aux_input_words rows
  have hx : Machine.Small s B (fun i ↦ (x i).width) := Small.budget fun _ _ h ↦ h
  let D : Env Ω := ⟨fun _ ↦ silent,s,fun i ↦ .pair (x i) (v i),B,
    (hw.add words).add (.const 1),hx.max width⟩
  have arg : Act D (fun i ↦ .pair (x i) (v i)) := Act.arg D rfl
  refine ⟨⟨words,width⟩,scalingTest_aux_begin (E := D) (fun _ ↦ rfl) arg arg.fst hp hn ?_⟩
  have data : SP D (fun i ↦ .pair (x i) (v i)) := Run.arg _
  have a : SP D (fun i ↦ .vec (m i) fun j ↦
      findingRegularSubmatrix_aux_reply (rows i) k (S i j)) := data.snd
  have idx := a.len.selectIndex good fun _ l hj ↦ ((a.pull l).get (i := Sigma.snd) hj).fst
  exact a.get (i := fun i ↦ Machine.pick (good i)) idx

/-- Charge the complete table of tests, then select a successful entry.
Excluding that reply makes the tabulation fail at its selected index. -/
private theorem findingRegularSubmatrix_aux_sweep
    (test : findingRegularSubmatrix_aux_spec k q d e)
    (hp : ∀ i, 0 < P i) (hn : ∀ i, 0 < N i)
    (hm : ∀ i, m i ≤ (P i+1)^k)
    (valid : ∀ i j, findingRegularSubmatrix_aux_valid (scalingTest_aux_matrix (rows i)) k
      (R i j) (S i j))
    (good : ∀ i, ∃ j, SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k (S i j))
    (prep : Act (make (fun i ↦ P i + N i) (fun i ↦ rationalRows (N i) (rows i))
      (findingRegularSubmatrix_aux_input_words rows))
      (fun i ↦ .vec (m i) fun j ↦ findingRegularSubmatrix_aux_request (rows i) (R i j) (S i j))) :
    findingRegularSubmatrix_aux_search rows k q := by
  let x := fun i ↦ rationalRows (N i) (rows i)
  let s := fun i ↦ P i + N i
  let E := make s x (findingRegularSubmatrix_aux_input_words rows)
  let r := fun i j ↦ findingRegularSubmatrix_aux_request (rows i) (R i j) (S i j)
  let v := fun i j ↦ findingRegularSubmatrix_aux_reply (rows i) k (S i j)
  let w := fun i ↦ Value.vec (m i) (v i)
  have tm : Time s m := by
    have h : Time s P := Small.base.mono fun _ ↦ Nat.le_add_right ..
    exact ((h.add (.const 1)).pow k).mono hm
  have arg : Act E x := Act.arg E rfl
  obtain ⟨idQ,a,ha,atime,aw⟩ := arg
  obtain ⟨p,run⟩ := prep
  have fit : Seed.Integral.Fits s E.pre (fun i ↦ .vec (m i) (r i)) := run.out
  obtain ⟨b,hb,bt,bw⟩ := run
  obtain ⟨t,ht,hw,ht'⟩ := findingRegularSubmatrix_aux_one (Ω := Steps m)
    (P := fun i ↦ P i.1) (N := fun i ↦ N i.1) (rows := fun i ↦ rows i.1)
    (R := fun i ↦ R i.1 i.2) (S := fun i ↦ S i.1 i.2) test (fun i ↦ valid i.1 i.2)
  let u := fun i (j : Fin (m i)) ↦ t ⟨i,j⟩
  obtain ⟨tt,tw⟩ := findingRegularSubmatrix_aux_cost_bounds (t := u) tm fit ht hw
  obtain ⟨fw,finish,c,hc,ct,cw⟩ := findingRegularSubmatrix_aux_select hp hn good tm
  let z := fun i ↦ (b i).join (RequestBatch.cost (r i) (u i))
  let cost := fun i ↦ (Cost.pair (a i) (z i) (x i) (w i)).join (c i)
  have op := ((((Small.const 1).add E.words).add fw.1).add
    ((E.words.add fw.1).add (.const 1))).pow 2
  refine ⟨.comp (.pair idQ (.comp p RequestBatch.batch)) finish,cost,
    (((((atime.add ((bt.add tt).add (.const 1))).add (.const 1)).add op).add ct).add (.const 1)),
    ((aw.max (bw.max tw)).max (E.width.max fw.2)).max cw,fun i ↦ ?_⟩
  let j := Machine.pick (good i)
  have h (l : Fin (m i)) (t' : Cost) (y : Value) :
      rowTrial (rows i) k q (r i l) t' y ↔ t' = u i l ∧ y = v i l := (ht' ⟨i,l⟩).2 t' y
  have ca : IExec idQ (x i) (a i) (x i) := ha i
  have cb : IExec p (x i) (b i) (.vec (m i) (r i)) := hb i
  have cc : IExec finish (.pair (x i) (.vec (m i) (v i))) (c i) (v i j) := hc i
  refine ⟨v i j,?_,?_,?_,?_⟩
  · intro post
    exact (RequestBatch.batch_run (P := fun _ ↦ True) ca cb cc
      (fun l t' y ↦ (h l t' y).trans (and_iff_left trivial).symm) post).trans
        (and_iff_right fun _ ↦ trivial)
  · have ht1 : (RequestBatch.cost (r i) (u i)).calls = m i :=
      RequestBatch.batch_calls fun l ↦ (ht' ⟨i,l⟩).1
    simpa only [cost,z,Cost.pair,Cost.join,(Seed.Integral.noCalls ca).1,
      (Seed.Integral.noCalls cb).1,(Seed.Integral.noCalls cc).1,zero_add,add_zero,ht1] using hm i
  · have ok : SuccessfulCandidate (scalingTest_aux_matrix (rows i)) k (S i j) :=
      Machine.pick_spec (good i)
    exact ⟨_,by simp only [v,findingRegularSubmatrix_aux_reply,decide_eq_true ok],ok⟩
  · intro use
    have eq (l : Fin (m i)) t' y :
        (rowTrial (rows i) k q (r i l) t' y ∧ y ≠ v i j) ↔
        (t' = u i l ∧ y = v i l) ∧ v i l ≠ v i j := by rw [h]; grind
    have all := ((RequestBatch.batch_run
      (call := fun x t y ↦ rowTrial (rows i) k q x t y ∧ y ≠ v i j)
      (P := fun l ↦ v i l ≠ v i j) ca cb cc eq (fun _ _ ↦ True)).mp use).1
    exact all j rfl

end

section
variable {Ω : Type} {P N : Ω → ℕ} {rows : ∀ i, Fin (P i) → Fractions (N i)}
    {k d e : ℕ} {q : ICode}

private theorem findingRegularSubmatrix_aux_positive
    (test : findingRegularSubmatrix_aux_spec k q d e)
    (hn : ∀ i, 0 < N i)
    (full : ∀ i, (scalingTest_aux_matrix (rows i)).rank = N i)
    (promise : ∀ i, ∃ S, RegularSelection (scalingTest_aux_matrix (rows i)) k S) :
    findingRegularSubmatrix_aux_search rows k q := by
  let A := fun i ↦ scalingTest_aux_matrix (rows i)
  let L := fun i ↦ choices (List.finRange (P i)) k
  let m := fun i ↦ (L i).length
  let R := fun i j ↦ findingRegularSubmatrix_aux_guess (A i) ((L i).get j)
  let S := fun i j ↦ findingRegularSubmatrix_aux_result (A i) (R i j)
  have hp (i) : 0 < P i := by
    have h : N i ≤ P i := (full i).symm.trans_le (by simpa using (A i).rank_le_card_height)
    exact (hn i).trans_le h
  refine findingRegularSubmatrix_aux_sweep (m := m) (S := S) (R := R) test hp hn ?_ ?_ ?_ ?_
  · intro i
    simp [m,L,choices_length]
  · intro i j
    refine ⟨?_,?_,findingRegularSubmatrix_aux_restored (full i) _⟩
    · have h := choices_card ((L i).get_mem j)
      unfold R findingRegularSubmatrix_aux_guess
      split
      · exact h
      simp
    unfold R findingRegularSubmatrix_aux_guess
    split
    · exact (Greedy.test ..).mp ‹_›
    rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _
  · intro i
    obtain ⟨U,hU⟩ := promise i
    obtain ⟨hcard,hgood⟩ := findingRegularSubmatrix_aux_good (full i) hU
    have hm : Greedy.basis (A i) Uᶜ ∈ L i := mem_choices List.mem_finRange hcard
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
    have hi := (Greedy.test (A i) _).mpr (Greedy.basis_spec (A i) Uᶜ).2.1
    refine ⟨j,?_⟩
    unfold S R findingRegularSubmatrix_aux_guess
    rw [hj,ite_eq_left hi]
    exact hgood
  let x := fun i ↦ rationalRows (N i) (rows i)
  let E := make (fun i ↦ P i + N i) x (findingRegularSubmatrix_aux_input_words rows)
  have arg : Act E x := Act.arg E rfl
  exact scalingTest_aux_begin (E := E) (fun _ ↦ rfl) arg arg hp hn
    (findingRegularSubmatrix_aux_prepare (rows := rows) (Run.arg E) k)

private theorem findingRegularSubmatrix_aux_split {C : Ω → Prop} [DecidablePred C]
    {s : Ω → ℕ} {B : Ω → ℕ → Prop} {b : {i // C i} → Cost} {c : {i // ¬ C i} → Cost}
    (f : Cost → ℕ)
    (hb : Machine.Small (fun i ↦ s i.1) (fun i ↦ B i.1) (fun i ↦ f (b i)))
    (hc : Machine.Small (fun i ↦ s i.1) (fun i ↦ B i.1) (fun i ↦ f (c i))) :
    Machine.Small s B (fun i ↦ f (if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩)) := by
  obtain ⟨d,hd⟩ := hb
  obtain ⟨e,he⟩ := hc
  refine ⟨max d e,fun i w h ↦ ?_⟩
  dsimp only
  split
  · rename_i hi
    exact (hd ⟨i,hi⟩ w h).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · rename_i hi
    exact (he ⟨i,hi⟩ w h).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private theorem findingRegularSubmatrix_aux_assemble
    (test : findingRegularSubmatrix_aux_spec k q d e)
    (full : ∀ i, (scalingTest_aux_matrix (rows i)).rank = N i)
    (promise : ∀ i, ∃ S, RegularSelection (scalingTest_aux_matrix (rows i)) k S) :
    findingRegularSubmatrix_aux_search rows k q := by
  let s := fun i ↦ P i + N i
  let x := fun i ↦ rationalRows (N i) (rows i)
  let E := make s x (findingRegularSubmatrix_aux_input_words rows)
  let C := fun i ↦ N i = 0
  have arg : Act E x := Act.arg E rfl
  obtain ⟨p,a,ha,ht,hw⟩ := arg.fst.empty
  obtain ⟨yes,b,bt,bw,hb⟩ := findingRegularSubmatrix_aux_zero
    (rows := fun i : {i // C i} ↦ rows i.val) test (fun i ↦ i.property)
  obtain ⟨no,c,ct,cw,hc⟩ := findingRegularSubmatrix_aux_positive
    (rows := fun i : {i // ¬ C i} ↦ rows i.val) test (fun i ↦ Nat.pos_of_ne_zero i.property)
    (fun i ↦ full i.val) (fun i ↦ promise i.val)
  let t := fun i ↦ if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩
  have tt : Time s (fun i ↦ (t i).time) :=
    findingRegularSubmatrix_aux_split (s := s) (C := C) (b := b) (c := c) Cost.time bt ct
  have tw : Machine.Small s E.pre (fun i ↦ (t i).bits) :=
    findingRegularSubmatrix_aux_split (s := s) (C := C) (b := b) (c := c) Cost.bits bw cw
  refine ⟨.branch p yes no,fun i ↦ (a i).join (t i),(ht.add tt).add (.const 1),hw.max tw,fun i ↦ ?_⟩
  have he : IExec p (rationalRows (N i) (rows i)) (a i) (.bit (decide (C i))) := ha i
  have hz := (Seed.Integral.noCalls he).1
  by_cases hi : C i
  · obtain ⟨out,run,calls,ok,used⟩ := hb ⟨i,hi⟩
    rw [decide_eq_true hi] at he
    refine ⟨out,?_,?_,ok,?_⟩
    · intro post
      rw [IWithRequests,RunSpec.branch,RequestBatch.iexec he]
      simp only [t,dite_eq_left hi]
      exact run _
    · simpa only [Cost.join,hz,zero_add,t,dite_eq_left hi] using calls
    intro use
    rw [IWithRequests,RunSpec.branch,RequestBatch.iexec he] at use
    exact used use
  · obtain ⟨out,run,calls,ok,used⟩ := hc ⟨i,hi⟩
    rw [decide_eq_false hi] at he
    refine ⟨out,?_,?_,ok,?_⟩
    · intro post
      rw [IWithRequests,RunSpec.branch,RequestBatch.iexec he]
      simp only [t,dite_eq_right hi]
      exact run _
    · simpa only [Cost.join,hz,zero_add,t,dite_eq_right hi] using calls
    intro use
    rw [IWithRequests,RunSpec.branch,RequestBatch.iexec he] at use
    exact used use

end

private structure findingRegularSubmatrix_aux_input (k : ℕ) where
  p : ℕ
  n : ℕ
  rows : Fin p → Fractions n
  full : (scalingTest_aux_matrix rows).rank = n
  promise : ∃ S, RegularSelection (scalingTest_aux_matrix rows) k S

/-- Claim 12.B (Finding a regular submatrix). Under the full-rank and deletion hypotheses
of Theorem 1.5, try at most (p + 1)^k independent guesses as in Appendix H. Charge
the search, restorations and tests, including failures. Return an actually tested
full-column-rank regular submatrix omitting rows of rank at most k. -/
theorem findingRegularSubmatrix :
    ∀ k : ℕ, ∃ (search test : ICode) (d e : ℕ),
      ∀ (p n : ℕ) (rows : Fin p → Fractions n),
        let A := Matrix.of fun i ↦ (rows i).val
        A.rank = n → (∃ S, RegularSelection A k S) →
        let input := rationalRows n rows
        let trial := rowTrial rows k test
        CountedRuns search trial ((p+1)^k) d e (p+n) input fun out ↦
          ∃ S, out = .pair (.bit true) (.mask S) ∧ SuccessfulCandidate A k S ∧
            UsedReply search input trial out := by
  intro k
  obtain ⟨test,d,e,ht⟩ := findingRegularSubmatrix_aux_test k
  obtain ⟨search,a,time,width,ok⟩ := findingRegularSubmatrix_aux_assemble
    (rows := fun i : findingRegularSubmatrix_aux_input k ↦ i.rows) (q := test) (k := k)
    (d := d) (e := e) ht (fun i ↦ i.full) (fun i ↦ i.promise)
  obtain ⟨D,hD⟩ := time.bound
  obtain ⟨F,hF⟩ := width
  refine ⟨search,test,D,F,?_⟩
  intro p n rows A full promise
  let i : findingRegularSubmatrix_aux_input k := ⟨p,n,rows,full,promise⟩
  obtain ⟨out,run,calls,⟨S,he,hs⟩,used⟩ := ok i
  intro input trial
  unfold CountedRuns
  apply (run _).mpr
  exact ⟨calls,by rw [one_mul]; exact hD i,by rw [one_mul]; exact hF i _ le_rfl,S,he,hs,used⟩

/-- The identity rows preserve primitivity. The rank condition on the vanishing
rows then makes the image a circuit in the real column space. -/
private theorem circuitImageOfIdentityRows {T : Mat ℤ p n} {r : Fin n → Fin p}
    (hi : T.submatrix r id = 1) {v : Vec ℤ n} (hv : IndexedCircuitDirection T v) :
    Circuit (Circuits.columns T) (T *ᵥ v) := by
  have row (j) : (T *ᵥ v) (r j) = v j := by
    change (T.submatrix r id *ᵥ v) j = _
    rw [hi,one_mulVec]
  have hn : T *ᵥ v ≠ 0 := fun he ↦ hv.1 (funext fun j ↦ (row j).symm.trans (congrFun he _))
  let w := intVec ℝ v
  have hm : Circuits.realMat T *ᵥ w = intVec ℝ (T *ᵥ v) :=
    (MinorBounds.realVec_mulVec T v).symm
  refine ⟨hn,⟨w,hm⟩,Nat.eq_one_of_dvd_one ?_,?_⟩
  · rw [← hv.2.1]
    apply Finset.dvd_gcd
    intro j _
    rw [← row j]
    exact Finset.gcd_dvd (f := fun i ↦ ((T *ᵥ v) i).natAbs) (Finset.mem_univ _)
  rintro _ hy ⟨x,rfl⟩ hs
  let Z := {i // (T *ᵥ v) i = 0}
  let A := T.submatrix (Subtype.val : Z → Fin p) id
  let K := LinearMap.ker (Circuits.realMat A).mulVecLin
  have hdim : Module.finrank ℝ K = 1 := by
    have h := (Circuits.realMat A).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at h
    have eq : Module.finrank ℝ (Circuits.columns A) + 1 = n := by
      rw [Distance.columns_rank]; exact hv.2.2
    change Module.finrank ℝ (Circuits.columns A) + Module.finrank ℝ K = n at h
    omega
  have hw : w ∈ K := by
    change Circuits.realMat A *ᵥ w = 0
    exact funext fun i ↦ (congrFun hm i.val).trans (Int.cast_eq_zero.mpr i.property)
  have hw' : w ≠ 0 := MinorBounds.realVec_eq_zero.not.mpr hv.1
  have he : Submodule.span ℝ {w} = K := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)) ((finrank_span_singleton hw').trans hdim.symm)
  have hx : x ∈ K := by
    change Circuits.realMat A *ᵥ x = 0
    exact funext fun i ↦ not_ne_iff.mp (fun h ↦ hs (show i.val ∈ Function.support
      ((Circuits.realMat T).mulVecLin x) from h) i.property)
  rw [← he,Submodule.mem_span_singleton] at hx
  obtain ⟨c,rfl⟩ := hx
  rw [mulVecLin_apply,mulVec_smul,hm] at hy ⊢
  have hc : c ≠ 0 := fun h ↦ hy (by rw [h,zero_smul])
  ext; simp [Function.mem_support, hc, intVec]

/-- Lemma 12.2 (Circuits on each block). Keep disjoint rectangular blocks of M with
each identity row in its column's block to obtain TU T₀. For each circuit direction v
of T₀, Mv spans a circuit line of col M and ‖(M − T₀)v‖∞ ≤ μ(col M) + 1. As in Corollary 10.4,
v is primitive and the rows of T₀ vanishing on v have rank n − 1.
The retained identity rows give full column rank. -/
theorem circuitsOnEachBlock :
    ∀ (M : Mat ℚ p n) (T₀ : Mat ℤ p n) (a : Fin p → ℕ) (b : Fin n → ℕ),
      TotallyUnimodular T₀ →
      (∀ i j, (T₀ i j : ℚ) = if a i = b j then M i j else 0) →
      (∀ j, ∃ i, M i = (1 : Mat ℚ n n) j ∧ a i = b j) →
      let R := M.map (Rat.castHom ℝ)
      let U := LinearMap.range R.mulVecLin
      ∀ v : Vec ℤ n, IndexedCircuitDirection T₀ v →
        (∃ f, Circuit U f ∧ ∃ c : ℝ, c ≠ 0 ∧ R *ᵥ intVec ℝ v = c • intVec ℝ f) ∧
        ∀ i, |((M - overQ T₀) *ᵥ intVec ℚ v) i| ≤ (Circuits.μ U : ℚ) + 1 := by
  intro M T a b ht hh hi R U v direction
  choose r hr hb using hi
  have hv := circuitImageOfIdentityRows (r := r) (T := T) (by
    ext i j
    apply Int.cast_injective (α := ℚ)
    rw [submatrix_apply,id_eq,hh,hr]
    by_cases h : i = j
    · subst j; simp [hb i]
    simp [h]) direction
  have rows (x : Vec ℝ n) (j) : (R *ᵥ x) (r j) = x j := by
    change (fun l ↦ (M (r j) l : ℝ)) ⬝ᵥ x = _
    rw [hr]
    simp [Matrix.one_apply,dotProduct,apply_ite ((↑) : ℚ → ℝ)]
  have keep (i j) : Circuits.realMat T i j = if a i = b j then R i j else 0 := by
    by_cases hj : a i = b j <;> simpa [R,Circuits.realMat,hj] using congrArg (Rat.castHom ℝ) (hh i j)
  have mul : Circuits.realMat T *ᵥ intVec ℝ v = intVec ℝ (T *ᵥ v) :=
    (MinorBounds.realVec_mulVec T v).symm
  have hv' : MinorBounds.Elementary (Circuits.columns T)
      (Circuits.realMat T *ᵥ intVec ℝ v) := by
    rw [mul]
    refine ⟨MinorBounds.realVec_eq_zero.not.mpr hv.1,hv.2.1,fun y hy hn ↦ ?_⟩
    change Function.support y ⊆ Function.support (MinorBounds.realVec (T *ᵥ v)) → _
    rw [MinorBounds.support_realVec]
    simpa [intVec,Function.support] using hv.2.2.2 y hn hy
  obtain ⟨hu,hu'⟩ := MinorBounds.elementary_image keep r hb rows hv'
  have hf : MinorBounds.Full T := mulVec_injective_iff.mp
    (fun x y he ↦ funext fun j ↦ (hu' x j).symm.trans ((congrFun he (r j)).trans (hu' y j)))
  have hzt := MinorBounds.unit_bound ht hf hv
  have hrange : RationalSpace U := MinorBounds.rational_range M
  obtain ⟨f,hn,hm,hg,hs⟩ := Decomposition.primitive (Decomposition.of_columns hrange) hu.mem hu.ne
  have hs' : Function.support (intVec ℝ f) ⊆ Function.support (R *ᵥ intVec ℝ v) := by
    change Function.support (MinorBounds.realVec f) ⊆ _
    rwa [MinorBounds.support_realVec]
  have he := hu.of_support hm (MinorBounds.realVec_eq_zero.not.mpr hn) hs'
  have hc : Circuit U f := by
    refine ⟨hn,hm,hg,fun y hy hy' ↦ ?_⟩
    rw [← MinorBounds.support_realVec f]
    exact he.minimal y hy' hy
  obtain ⟨c,eq⟩ := he.line hu.mem (hu.minimal _ hm he.ne hs').ge
  have hne : c ≠ 0 := fun e ↦ hu.ne (eq.trans (by rw [e,zero_smul]))
  refine ⟨⟨f,hc,c,hne,eq⟩,fun i ↦ ?_⟩
  have hvn : v ≠ 0 := fun e ↦ hv.1 (by rw [e,mulVec_zero])
  obtain ⟨j,hj⟩ := MinorBounds.exists_coord hvn
  have heq (l) : (R *ᵥ intVec ℝ v) l = c * f l := congrFun eq l
  have hc' : |c| ≤ 1 := by
    have h := heq (r j)
    rw [rows] at h
    have hnz : f (r j) ≠ 0 := fun e ↦ hj (by simpa [intVec,e] using h)
    have ha : (1 : ℝ) ≤ |(f (r j) : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
    refine (le_mul_of_one_le_right (abs_nonneg c) ha).trans ?_
    rw [← abs_mul,← h,← hu' (intVec ℝ v) j,mul]
    unfold intVec; exact_mod_cast hzt (r j)
  have hm' := (circuitEntries.1 _ _ hrange).2 _ hc i
  have hz : |(f i : ℝ)| ≤ (Circuits.μ U : ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hm'
  have hm'' : |(M *ᵥ intVec ℚ v) i| ≤ (Circuits.μ U : ℚ) := by
    have h : ((M *ᵥ intVec ℚ v) i : ℝ) = (R *ᵥ intVec ℝ v) i := by
      simp [R,mulVec,dotProduct,intVec]
    have ha : |((M *ᵥ intVec ℚ v) i : ℝ)| ≤ (Circuits.μ U : ℝ) := by
      rw [h,heq,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans hz
    exact_mod_cast ha
  rw [sub_mulVec,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add hm'' ?_)
  change |(T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ v) i| ≤ 1
  have h : ((T *ᵥ v) i : ℚ) = (T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ v) i :=
    (Int.castRingHom ℚ).map_mulVec T v i
  rw [← h]
  exact_mod_cast hzt i

end GroupOptimization.GroupConstrainedIP
