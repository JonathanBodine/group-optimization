import GroupOptimization.GroupConstrainedIP.Lemmas.AdjoiningAColumnAndRankOneChanges
import GroupOptimization.Regular.Basic

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Claims I.B and I.C. The proof of Theorem 15.6 observes two distinct nonunit
magnitudes by one row exchange. Choose a whenever it occurs in this pair.
Choose 2a + 1 only for the pair a + 1, 2a + 1. -/
def PreferredBasis (A : Mat ℤ p n) (r : Fin n → Fin p) (a : ℤ) :=
  let d := |(A.submatrix r id).det|
  ∃ i j, let other := |(A.submatrix (Function.update r i j) id).det|
         (d = a ∧ (other = a+1 ∨ other = 2*a+1)) ∨
         (d = 2*a+1 ∧ other = a+1)

namespace MinorBasis

/-- Claims I.B and I.C. The intermediate magnitude ζ between a and 2a+1. -/
def ζ (a : ℤ) := a+1

/-- Claims I.B and I.C. The preferred determinant magnitude is a for ν = 1 and
2a+1 for ν = 2. -/
def d (a ν : ℤ) := ν * ζ a - 1

/-- Claims I.B and I.C. Normalize A on the selected row basis B. -/
def M (A : Mat ℤ p n) (r : Fin n → Fin p) := Regular.normalize (overQ A) r

end MinorBasis

/-- Claims I.B and I.C. The basis magnitudes are a and one of a+1 or 2a+1,
or else 2a+1 and a+1. After selecting the first, d = ν(a+1) − 1 and M = AB⁻¹.
No single exchange now gives a unit basis. -/
def ChosenBasis (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) :=
  let d := MinorBasis.d a ν
  3 ≤ a ∧ (ν = 1 ∨ ν = 2) ∧ Primitive A ∧
  (∀ I : Fin n → Fin p, InMinorSet a (A.submatrix I id).det) ∧
  PreferredBasis A r a ∧ |(A.submatrix r id).det| = d ∧
  ∀ i j, |(d : ℚ) * MinorBasis.M A r i j| ≠ 1

/-- Equation (I.1). Pairs for 1, a, a+1 and 2a+1 in order. Negate both coefficients
for the negative magnitudes. -/
def magnitudePairs (ν : ℤ) : Fin 4 → ℤ × ℤ :=
  ![(-1,ν), (1,1-ν), (0,1), (1,2-ν)]

/-- Claim I.B. With the preferred basis and no unit exchange, T is the TU part
of M and u,v are the nonzero ternary factors of its rank-one correction.
Adjoining the row vᵀ to T gives the minor bound for Theorem 15.6. -/
def FractionalPart (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ)
    (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) :=
  TotallyUnimodular T ∧ u ≠ 0 ∧ v ≠ 0 ∧ Ternary u ∧ Ternary v ∧
    MinorBasis.M A r =
      overQ T + ((MinorBasis.ζ a : ℚ) / MinorBasis.d a ν) • overQ (vecMulVec u v) ∧
    AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) 2

theorem ChosenBasis.scaled {A : Mat ℤ p n} {r : Fin n → Fin p} {a ν : ℤ}
    (h : ChosenBasis A r a ν) :
    let d := MinorBasis.d a ν
    Affine.Ratio a ν d ∧ Affine.Scaled a d (Affine.numerator A r) ∧
    (∀ i j, |Affine.numerator A r i j| ≠ 1) ∧
    ∃ i j, ¬ d ∣ Affine.numerator A r i j := by
  intro d
  obtain ⟨ha, hν, _, hs, ⟨j,i,hp⟩, hb, hn⟩ := h
  have hr : Affine.Ratio a ν d := ⟨ha,hν,rfl⟩
  refine ⟨hr, Affine.numerator_scaled hr.ne hb hs, ?_, i, j, ?_⟩
  · intro x y he
    apply hn x y
    have hv := congrFun (congrFun (Affine.numerator_cast hr.ne hb) x) y
    change (Affine.numerator A r x y : ℚ) = (d : ℚ) * Affine.normalized A r x y at hv
    change |(d : ℚ) * Affine.normalized A r x y| = 1
    rw [← hv, ← Int.cast_abs, he, Int.cast_one]
  · intro hd
    rw [Affine.entry_minor] at hd
    have hsg : |(A.submatrix r id).det.sign| = 1 := by
      have hne : (A.submatrix r id).det ≠ 0 := abs_ne_zero.mp (hb.symm ▸ hr.ne)
      rw [Affine.int_sign, ite_eq_right hne]
      split <;> norm_num
    rw [← dvd_abs, abs_mul, hsg, one_mul] at hd
    change |(A.submatrix r id).det| = d at hb
    dsimp only at hp
    rw [hb] at hp
    rcases hp with ⟨h1,h2|h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2] at hd
      have hv : a ∣ 1 := by simpa using (dvd_sub hd (dvd_refl a))
      have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hv
      omega
    · rw [h1,h2] at hd
      have hv : a ∣ 1 := by simpa using (dvd_sub hd (dvd_mul_left a 2))
      have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hv
      omega
    · rw [h1,h2] at hd
      have := Int.le_of_dvd (by omega : 0 < a + 1) hd
      omega

private theorem rankOneFractionalPart_aux_normalize {A T : Mat ℤ p n} {r : Fin n → Fin p}
    {a ν : ℤ} {u : Vec ℤ p} {v : Vec ℤ n} (h : ChosenBasis A r a ν)
    (eq : Affine.numerator A r = MinorBasis.d a ν • T + (a+1) • vecMulVec u v) :
    MinorBasis.M A r =
      overQ T + ((MinorBasis.ζ a : ℚ) / MinorBasis.d a ν) • overQ (vecMulVec u v) := by
  let d := MinorBasis.d a ν
  have hb : |(A.submatrix r id).det| = d := h.2.2.2.2.2.1
  have he := Affine.numerator_cast h.scaled.1.ne hb
  rw [eq] at he
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast h.scaled.1.ne
  change Affine.normalized A r = overQ T + (((a+1 : ℤ) : ℚ) / d) • overQ (vecMulVec u v)
  ext x y
  have hh := congrFun (congrFun he x) y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, overQ, Matrix.map_apply,
    Int.coe_castRingHom, Int.cast_add, Int.cast_mul] at hh ⊢
  field_simp
  linarith

/-- Claim I.B, equation (I.2). Each square minor of T + λuvᵀ has integral affine
coefficients satisfying both unit bounds used in Proposition 15.8. -/
def TwoUnitMinors (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (ν : ℤ) :=
  ∀ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), ∃ σ ξ : ℤ,
    (∀ t : ℤ, ((T + t • vecMulVec u v).submatrix I J).det = σ + t * ξ) ∧
    |σ| ≤ 1 ∧ |ξ + (ν-1)*σ| ≤ 1

/-- Claim I.B. Supply A, the ordered row indices of B and the integers a and ν.
The potentially large value a occupies a rational register. -/
def selectedBasisInput (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) : Value :=
  .pair (.integerMatrix A) (.pair (.vec n fun i ↦ .idx (r i).val) (.pair (.rat a) (.rat ν)))

/-- Nonintegrality supplies a nonzero entry in the second array of signed coefficients. -/
private theorem rankOneFractionalPart_aux_nonzero {A : Mat ℤ p n} {r : Fin n → Fin p}
    {a ν : ℤ} (h : ChosenBasis A r a ν) :
    ∃ i j, ((Affine.numerator A r).map (Affine.extra a ν)) i j ≠ 0 := by
  obtain ⟨hr, hy, _, i, j, hp⟩ := h.scaled
  refine ⟨i, j, fun hz ↦ hp ?_⟩
  have he := hr.decode (hy.entry hr.ne i j)
  rw [Matrix.map_apply] at hz
  rw [hz, mul_zero, add_zero] at he
  exact ⟨_, he⟩

/-- The two bounds hold at the pivot selected by the search, independently of
which entry witnessed nonintegrality of the basis coordinates. -/
private theorem rankOneFractionalPart_aux_correct {A : Mat ℤ p n} {r : Fin n → Fin p}
    {a ν : ℤ} (h : ChosenBasis A r a ν) {i : Fin p} {j : Fin n}
    (hp : ((Affine.numerator A r).map (Affine.extra a ν)) i j ≠ 0) :
    let T := (Affine.numerator A r).map (Affine.whole a)
    let U := (Affine.numerator A r).map (Affine.extra a ν)
    let u := U.col j
    let v := Affine.signedRow U i j
    FractionalPart A r a ν T u v ∧ TwoUnitMinors T u v ν := by
  intro T U u v
  obtain ⟨hr, hy, hn, _⟩ := h.scaled
  obtain ⟨he, ht, hu⟩ := hy.decompose hr hn
  obtain ⟨_, hj, hv, heq⟩ := (hy.cross hr he hu).pivot hu hp
  have hune : u ≠ 0 := fun hz ↦ hp (congrFun hz i)
  have hvne : v ≠ 0 := fun hz ↦ one_ne_zero (hj.symm.trans (congrFun hz j))
  obtain ⟨htu, hs⟩ := hy.controlWith Affine.tuFromObstruction hr he ht (hy.cross hr he hu)
  rw [heq] at he hs
  have linear (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n) (t : ℤ) :
      ((T + t • vecMulVec u v).submatrix I J).det = (T.submatrix I J).det +
        t * Affine.slope (T.submatrix I J) (vecMulVec (u ∘ I) (v ∘ J)) :=
    Affine.det_outer (T.submatrix I J) (u ∘ I) (v ∘ J) t
  have bounds : TwoUnitMinors T u v ν := by
    intro k I J
    refine ⟨_, _, linear k I J, Affine.tu_minor htu I J, ?_⟩
    rw [← abs_neg, show ∀ x y : ℤ, -(x + (ν-1)*y) = (1-ν)*y - x by intros; ring]
    exact hs k I J
  refine ⟨⟨htu, hune, hvne, fun x ↦ hu x j, hv, rankOneFractionalPart_aux_normalize h he, ?_⟩,
    bounds⟩
  have hν : |1-ν| ≤ 1 := by rcases hr.branch with hν|hν <;> norm_num [hν]
  apply (minorsAfterAdjoiningRow T u v (1-ν) 1 1 hune hν le_rfl le_rfl).2
  intro k I J
  refine ⟨_, _, linear k I J, Affine.tu_all htu k I J, ?_⟩
  have hξ := hs k I J
  rw [← Int.natCast_natAbs] at hξ
  exact_mod_cast hξ

private structure rankOneFractionalPart_aux_input where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n
  r : Fin n → Fin p
  a : ℤ
  ν : ℤ
  chosen : ChosenBasis A r a ν

private def rankOneFractionalPart_aux_src (z : rankOneFractionalPart_aux_input) :=
  selectedBasisInput z.A z.r z.a z.ν

private def rankOneFractionalPart_aux_size (z : rankOneFractionalPart_aux_input) := z.p + z.n

private theorem rankOneFractionalPart_aux_words :
    Time rankOneFractionalPart_aux_size fun z ↦ (rankOneFractionalPart_aux_src z).words := by
  have hp : Time rankOneFractionalPart_aux_size (fun z ↦ z.p) :=
    Small.base.mono fun z ↦ Nat.le_add_right _ _
  have hn : Time rankOneFractionalPart_aux_size (fun z ↦ z.n) :=
    Small.base.mono fun z ↦ Nat.le_add_left _ _
  have mat := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  have indices := ((hn.mul hp).add hn).add (.const 1)
  refine ((mat.add indices).add (.const 5)).mono fun z ↦ ?_
  have hw : (Value.integerMatrix z.A).words = z.p * (z.n + z.n + 1) + z.p + 1 :=
    Value.mat_words (overQ z.A)
  have hr : (∑ i, ((z.r i).val + 1)) ≤ z.n * z.p := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
      show (z.r i).val + 1 ≤ z.p from (z.r i).isLt)
  simp only [rankOneFractionalPart_aux_src, selectedBasisInput, Value.words, hw]
  omega

/-- Decode the signed pair in (I.1) using comparisons on rational registers. -/
private theorem rankOneFractionalPart_aux_decode {Ω : Type} {E : Env Ω} {a ν x : Ω → ℤ}
    (ha : SP E (fun z ↦ .rat (a z))) (hν : SP E (fun z ↦ .rat (ν z)))
    (hx : SP E (fun z ↦ .rat (x z))) :
    SP E (fun z ↦ .rat (Affine.whole (a z) (x z))) ∧
    SP E (fun z ↦ .rat (Affine.extra (a z) (ν z) (x z))) := by
  have s : SP E (fun z ↦ .rat (x z).sign) := by
    have neg := (hx.ltQ (Run.zeroQ E)).iteQ (Run.oneQ E).negQ (Run.oneQ E)
    refine ((hx.eqQ (Run.zeroQ E)).iteQ (Run.zeroQ E) neg).congr fun _ ↦ ?_
    simp [Affine.int_sign]
  have hl : SP E (fun z ↦ .rat (Affine.leftOf (a z) (x z))) := by
    refine ((hx.absQ.eqQ ha).iteQ (Run.zeroQ E) s).congr fun _ ↦ ?_
    simp [Affine.leftOf, ← Int.cast_abs]
  have hr : SP E (fun z ↦ .rat (Affine.rightOf (a z) (x z))) := by
    have hy := hx.absQ.eqQ (ha.addQ (Run.oneQ E))
    refine ((hx.absQ.eqQ (Run.oneQ E)).iteQ s (hy.iteQ (Run.zeroQ E) s.negQ)).congr fun _ ↦ ?_
    simp [Affine.rightOf, ← Int.cast_abs]
    norm_cast
  exact ⟨hr.negQ.congr fun _ ↦ by simp [Affine.whole],
    (hl.addQ ((hν.subQ (Run.oneQ E)).mulQ hr)).congr fun _ ↦ by simp [Affine.extra]⟩

section

variable {E : Env rankOneFractionalPart_aux_input}

/-- Eliminate on the supplied rows and scale the product by the absolute determinant. -/
private theorem rankOneFractionalPart_aux_numerator (hx : SP E rankOneFractionalPart_aux_src) :
    SP E (fun z ↦ .mat (overQ (Affine.numerator z.A z.r))) := by
  have ha : SP E (fun z ↦ .mat (overQ z.A)) := hx.fst
  have hr : SP E (fun z ↦ .indices fun j ↦ (z.r j).val) := hx.snd.fst
  have hb : SP E (fun z ↦ .mat (overQ (z.A.submatrix z.r id))) := ha.pickRows hr
  have hdet (z : rankOneFractionalPart_aux_input) :
      |(z.A.submatrix z.r id).det| = MinorBasis.d z.a z.ν := z.chosen.2.2.2.2.2.1
  have hInv := hb.invertQ fun z ↦
    isUnit_iff_ne_zero.mp (Affine.basisUnit z.chosen.scaled.1.ne (hdet z))
  have hd : SP E (fun z ↦ .rat (MinorBasis.d z.a z.ν)) :=
    hb.determinant.absQ.congr fun z ↦ by
      rw [← IP.Lattice.Inverse.detCast, ← Int.cast_abs, hdet]
  exact ((ha.matrixMul hInv hr.len).matrixScale hd).congr fun z ↦
    congrArg Value.mat (Affine.numerator_cast z.chosen.scaled.1.ne (hdet z)).symm

/-- Select a row meeting the support, then a nonzero coordinate in that row.
The output factors are the pivot column and the signed pivot row. -/
private theorem rankOneFractionalPart_aux_select
    {U : ∀ z : rankOneFractionalPart_aux_input, Mat ℤ z.p z.n}
    (hU : SP E (fun z ↦ .mat (overQ (U z)))) (hn : SP E (fun z ↦ .idx z.n))
    (h : ∀ z, ∃ i j, U z i j ≠ 0) :
    ∃ (i : ∀ z : rankOneFractionalPart_aux_input, Fin z.p)
      (j : ∀ z : rankOneFractionalPart_aux_input, Fin z.n),
      SP E (fun z ↦ .pair (.integerVector ((U z).col (j z)))
        (.integerVector (Affine.signedRow (U z) (i z) (j z)))) ∧
      ∀ z, U z (i z) (j z) ≠ 0 := by
  have hi := hU.len.selectIndex (R := fun z i ↦ ∃ j, U z i j ≠ 0) h (by
    intro _ l hi
    have row := (hU.pull l).line hi
    have test := (hn.pull l).any (R := fun z j ↦ U z.1 z.2 j ≠ 0) fun D r hj ↦
      (((row.pull r).entry hj).eqQ (Run.zeroQ D)).neg.iff (by intro; simp [overQ])
    exact test.congr fun _ ↦ congrArg Value.bit
      (congrArg (@decide _) (Subsingleton.elim _ _)))
  let i := fun z ↦ pick (h z)
  have row : SP E (fun z ↦ .heights (U z (i z))) := hU.line hi
  have hj := hn.selectIndex (R := fun z j ↦ U z (i z) j ≠ 0)
    (fun z ↦ pick_spec (h z)) (by
      intro D l hj
      exact (((row.pull l).entry hj).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ by simp)
  let j := fun z ↦ pick (pick_spec (h z))
  have pivot : SP E (fun z ↦ .rat (U z (i z) (j z))) := row.entry hj
  exact ⟨i, j, (hU.matrixColumn hj).both (pivot.timesHeights row),
    fun z ↦ pick_spec (pick_spec (h z))⟩

private def rankOneFractionalPart_aux_accept (z : rankOneFractionalPart_aux_input) (out : Value) :=
  ∃ T u v, out = .pair (.integerMatrix T) (.pair (.integerVector u) (.integerVector v)) ∧
    FractionalPart z.A z.r z.a z.ν T u v ∧ TwoUnitMinors T u v z.ν

private theorem rankOneFractionalPart_aux_program (hx : SP E rankOneFractionalPart_aux_src) :
    ∃ out, SP E out ∧ ∀ z, rankOneFractionalPart_aux_accept z (out z) := by
  let Y := fun z : rankOneFractionalPart_aux_input ↦ Affine.numerator z.A z.r
  let T := fun z ↦ (Y z).map (Affine.whole z.a)
  let U := fun z ↦ (Y z).map (Affine.extra z.a z.ν)
  have hy := rankOneFractionalPart_aux_numerator hx
  have ha : SP E (fun z ↦ .rat z.a) := hx.snd.snd.fst
  have hν : SP E (fun z ↦ .rat z.ν) := hx.snd.snd.snd
  have ht : SP E (fun z ↦ .mat (overQ (T z))) := by
    refine hy.len.vec fun _ l hi ↦ ?_
    have row := (hy.pull l).line hi
    refine row.len.vector fun D r hj ↦ ?_
    have x : SP D (fun z ↦ .rat (Y z.1.1 z.1.2 z.2)) := (row.pull r).entry hj
    exact (rankOneFractionalPart_aux_decode (ha.pull (r.trans l)) (hν.pull (r.trans l)) x).1
  have hu : SP E (fun z ↦ .mat (overQ (U z))) := by
    refine hy.len.vec fun _ l hi ↦ ?_
    have row := (hy.pull l).line hi
    refine row.len.vector fun D r hj ↦ ?_
    have x : SP D (fun z ↦ .rat (Y z.1.1 z.1.2 z.2)) := (row.pull r).entry hj
    exact (rankOneFractionalPart_aux_decode (ha.pull (r.trans l)) (hν.pull (r.trans l)) x).2
  obtain ⟨i, j, hf, hp⟩ := rankOneFractionalPart_aux_select hu hx.snd.fst.len
    (fun z ↦ rankOneFractionalPart_aux_nonzero z.chosen)
  exact ⟨_, ht.both hf, fun z ↦ ⟨T z, (U z).col (j z), Affine.signedRow (U z) (i z) (j z),
    rfl, rankOneFractionalPart_aux_correct z.chosen (hp z)⟩⟩

end

open Certificates in
/-- The row tuple is nonempty and a is nonzero. These supply the index
and rational units needed to run the arithmetic code on the stated input. -/
private theorem rankOneFractionalPart_aux_run :
    let E := make rankOneFractionalPart_aux_size rankOneFractionalPart_aux_src
      rankOneFractionalPart_aux_words
    ∃ out, Act E out ∧ ∀ z, rankOneFractionalPart_aux_accept z (out z) := by
  intro E
  obtain ⟨out, hout, ok⟩ := rankOneFractionalPart_aux_program (E := E) (Run.arg E)
  refine ⟨out, ?_, ok⟩
  have hn (z : rankOneFractionalPart_aux_input) : 0 < z.n := by
    obtain ⟨_, j, _⟩ := rankOneFractionalPart_aux_nonzero z.chosen
    exact j.pos
  have fit : Seed.Integral.Fits E.N E.pre rankOneFractionalPart_aux_src := ⟨E.words,E.width⟩
  have start := Seed.Integral.start hn fit
  have units := start.comp start.out.first
  have idx : Act E (fun _ ↦ .idx 1) := ⟨_, units.comp units.out.first⟩
  have arg : Act E rankOneFractionalPart_aux_src := Act.arg _ rfl
  have a := arg.snd.snd.fst
  have nz (z : rankOneFractionalPart_aux_input) : (z.a : ℚ) ≠ 0 := by
    have ha := z.chosen.1
    exact_mod_cast (show z.a ≠ 0 by omega)
  have one : Act E (fun _ ↦ .rat 1) :=
    (a.pair a).reg .divQ .divQ (fun z ↦ by simp [WithLiterals.Prim.eval, nz z])
      (fun z ↦ by simp [Prim.eval, nz z])
  obtain ⟨_, init⟩ := (idx.pair one).pair arg
  obtain ⟨_, run⟩ := Seed.Integral.simulated (hout.integer fun _ ↦ rfl)
  exact ⟨_, init.comp run⟩

/-- Claim I.B (Rank-one fractional part). From the basis selected in the proof of
Theorem 15.6, construct T TU and u,v nonzero ternary with AB⁻¹ = T + ((a+1)/d)uvᵀ
and every square minor of T with vᵀ adjoined bounded by two in magnitude.
The same decomposition satisfies (I.2) for recognition.
Operations are polynomial in p+n and register sizes polynomial in p+n and input width. -/
theorem rankOneFractionalPart :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ),
      ChosenBasis A r a ν →
      Runs q d e (p+n) (selectedBasisInput A r a ν) fun out ↦
        ∃ T u v, out = .pair (.integerMatrix T) (.pair (.integerVector u) (.integerVector v)) ∧
          FractionalPart A r a ν T u v ∧ TwoUnitMinors T u v ν := by
  obtain ⟨_, h, ok⟩ := rankOneFractionalPart_aux_run
  obtain ⟨q, d, e, run⟩ := Certificates.Act.finish (accept := rankOneFractionalPart_aux_accept) h ok
  exact ⟨q, d, e, fun p n A r a ν hc ↦ run ⟨p, n, A, r, a, ν, hc⟩⟩

namespace Coordinates

variable {B : Mat ℤ n n} {d : ℤ} {v : Vec ℤ n} {j : Fin n}

/-- Facts needed for the lattice argument. A negative unit pivot
also works. -/
structure LatticeRow (B : Mat ℤ n n) (v : Vec ℤ n) (d : ℤ) (j : Fin n) : Prop where
  pos : 0 < d
  det : |B.det| = d
  unit : |v j| = 1
  dvd : ∀ k, d ∣ (v ᵥ* B) k

/-- Divided row for the new variable. -/
def quotient (B : Mat ℤ n n) (v : Vec ℤ n) (d : ℤ) (k : Fin n) := (v ᵥ* B) k / d

/-- Unimodular coordinates. -/
def replaced (B : Mat ℤ n n) (v : Vec ℤ n) (d : ℤ) (j : Fin n) :=
  B.updateRow j (quotient B v d)

/-- Integral inverse of the replaced matrix. -/
def inverse (B : Mat ℤ n n) (v : Vec ℤ n) (d : ℤ) (j : Fin n) :=
  (replaced B v d j).det.sign • (replaced B v d j).adjugate

namespace LatticeRow

variable (L : LatticeRow B v d j)

include L

theorem lift : d • quotient B v d = v ᵥ* B :=
  funext fun k ↦ Int.mul_ediv_cancel' (L.dvd k)

theorem action (x : Vec ℤ n) :
    v ⬝ᵥ (B *ᵥ x) = d * (quotient B v d ⬝ᵥ x) := by
  rw [dotProduct_mulVec, ← L.lift, smul_dotProduct, smul_eq_mul]

theorem unimodular : (replaced B v d j).det.natAbs = 1 := by
  have he : d * (replaced B v d j).det = v j * B.det := by
    rw [replaced, ← det_updateRow_smul, L.lift, vecMul_eq_sum, det_updateRow_sum, smul_eq_mul]
  have hh := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos L.pos, L.unit, L.det, one_mul, ← Int.natCast_natAbs] at hh
  exact_mod_cast (mul_left_cancel₀ L.pos.ne' (hh.trans (mul_one d).symm))

theorem left_inv : inverse B v d j * replaced B v d j = 1 := by
  rw [inverse, smul_mul_assoc, adjugate_mul, smul_smul, Int.sign_mul_self, L.unimodular, Nat.cast_one, one_smul]

theorem right_inv : replaced B v d j * inverse B v d j = 1 := by
  rw [inverse, Matrix.mul_smul, mul_adjugate, smul_smul, Int.sign_mul_self,
    L.unimodular, Nat.cast_one, one_smul]

end LatticeRow

/-- Replace the distinguished coordinate by the auxiliary scalar
before reversing the unimodular basis change. -/
def restore (B : Mat ℤ n n) (v : Vec ℤ n) (d : ℤ) (j : Fin n) (z : Vec ℤ n) (t : ℤ) :=
  inverse B v d j *ᵥ Function.update z j t

namespace LatticeRow

variable (L : LatticeRow B v d j)

include L

theorem read (z : Vec ℤ n) (t : ℤ) :
    replaced B v d j *ᵥ restore B v d j z t = Function.update z j t := by
  rw [restore,mulVec_mulVec,L.right_inv,one_mulVec]

theorem read_last (z : Vec ℤ n) (t : ℤ) :
    quotient B v d ⬝ᵥ restore B v d j z t = t := by
  have hv := L.read z t
  rw [replaced,updateRow_mulVec] at hv
  simpa using congrFun hv j

theorem roundtrip (x : Vec ℤ n) :
    restore B v d j (B *ᵥ x) (quotient B v d ⬝ᵥ x) = x := by
  rw [restore, ← updateRow_mulVec, ← replaced,mulVec_mulVec,L.left_inv,one_mulVec]

/-- The extension satisfies the exact correction formula in the
manuscript, even away from the lattice constraint. -/
theorem correction (z : Vec ℤ n) (t : ℤ) :
    B *ᵥ restore B v d j z t =
      z - (v ⬝ᵥ z - d*t) • Pi.single j (v j) := by
  let x := restore B v d j z t
  let w := B *ᵥ x
  have hw : v ⬝ᵥ w = d*t := (L.action x).trans (by rw [show quotient B v d ⬝ᵥ x = t from L.read_last ..])
  have h (k : Fin n) (hne : k ≠ j) : w k = z k := by
    have he := L.read z t
    rw [replaced, updateRow_mulVec] at he
    simpa [hne] using congrFun he k
  have hsing : z-w = Pi.single j (z j - w j) := by
    ext k
    by_cases hn : k = j
    · simp [hn]
    · simp [hn,h k hn]
  have hz : v ⬝ᵥ z - d*t = v j * (z j - w j) := by
    rw [← hw, ← dotProduct_sub, hsing,dotProduct_single]
  have hs : v j * v j = 1 := by
    rcases eq_or_eq_neg_of_abs_eq L.unit with he|he <;> simp [he]
  change w = _
  ext k
  by_cases hn : k = j
  · subst k
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,hz, mul_right_comm,
      hs, one_mul, sub_sub_cancel]
  · simp [hn,h k hn]

theorem recover {z : Vec ℤ n} {t : ℤ} (he : v ⬝ᵥ z = d*t) :
    B *ᵥ restore B v d j z t = z := by
  rw [L.correction, he, sub_self, zero_smul, sub_zero]

end LatticeRow

/-- The distinguished row is integral since ν(a+1) is one modulo d. -/
theorem divides {A T : Mat ℤ p n} {u : Vec ℤ p} {ν ζ : ℤ} {i : Fin p}
    (h : d = ν * ζ - 1) (hd : 0 < d) (hb : |B.det| = d)
    (hu : |u i| = 1)
    (he : overQ A * (overQ B)⁻¹ = overQ T + ((ζ : ℚ) / d) • overQ (vecMulVec u v))
    (k : Fin n) : d ∣ (v ᵥ* B) k := by
  have hn : IsUnit (overQ B).det := by
    rw [isUnit_iff_ne_zero]
    change (B.map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    have hx : 0 < |B.det| := hb.symm ▸ hd
    exact_mod_cast abs_pos.mp hx
  have he' : d • A = (d • T + ζ • vecMulVec u v) * B := by
    have hv : overQ A = (overQ T + ((ζ : ℚ) / d) • overQ (vecMulVec u v)) * overQ B := by
      rw [← he, Matrix.mul_assoc, nonsing_inv_mul _ hn, Matrix.mul_one]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hh := congrArg (fun M : Mat ℚ p n ↦ (d : ℚ) • M) hv
    rw [← Matrix.smul_mul, smul_add, smul_smul, mul_div_cancel₀ _ hd'] at hh
    ext x y
    have hxy := congrFun (congrFun hh x) y
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      overQ, Matrix.map_apply, Int.coe_castRingHom] at hxy ⊢
    exact_mod_cast hxy
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, vecMulVec_mul] at he'
  have hv := congrFun (congrFun he'.symm i) k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply] at hv
  have hsq : u i * u i = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hu with h|h <;> simp [h]
  have hw : ζ*(v ᵥ* B) k = d*(u i*(A i k - (T*B) i k)) := by
    linear_combination u i * hv - ζ*(v ᵥ* B) k * hsq
  refine ⟨ν*(u i*(A i k - (T*B) i k)) - (v ᵥ* B) k, ?_⟩
  rw [h] at hw ⊢
  linear_combination ν * hw

end Coordinates

open Coordinates in
/-- Claim I.C (An integral change of variables). Under the standing basis and decomposition
of Claim I.B, the change of variables is a bijection onto vᵀz = dt. Its inverse
extends to the ambient lattice by correcting z along w = vⱼeⱼ for any unit entry vⱼ.
The equation for B times the extension specifies B⁻¹(z − w(vᵀz − dt)) on all inputs. -/
theorem integralChangeOfVariables :
    ∀ (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) T u v,
      ChosenBasis A r a ν → FractionalPart A r a ν T u v →
      let B := A.submatrix r id
      let d := MinorBasis.d a ν
      -- BijOn requires every image to satisfy vᵀz = dt, so the division is exact.
      let f := fun x ↦ (B *ᵥ x, (v ⬝ᵥ (B *ᵥ x)) / d)
      Set.BijOn f Set.univ {zt | v ⬝ᵥ zt.1 = d * zt.2} ∧
      (∃ j, |v j| = 1) ∧
      ∀ j, |v j| = 1 → ∃ g : (Vec ℤ n × ℤ) →ₗ[ℤ] Vec ℤ n,
        Function.LeftInverse g f ∧
        ∀ z t, B *ᵥ g (z,t) = z - (v ⬝ᵥ z - d*t) • Pi.single j (v j) := by
  intro A r a ν T u v hc hf B d f
  obtain ⟨ha, hν, _, _, _, hb, _⟩ := hc
  obtain ⟨_, hu, hv, tu, tv, he, _⟩ := hf
  have hd : 0 < d := by unfold d MinorBasis.d MinorBasis.ζ; rcases hν with rfl|rfl <;> omega
  have unit (w : Vec ℤ n) (hw : w ≠ 0) (tw : Ternary w) : ∃ j, |w j| = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact ⟨j, le_antisymm (tw j) (Int.add_one_le_of_lt (abs_pos.mpr hj))⟩
  suffices ∀ j, |v j| = 1 →
      Set.BijOn f Set.univ {zt | v ⬝ᵥ zt.1 = d * zt.2} ∧
      ∃ g : (Vec ℤ n × ℤ) →ₗ[ℤ] Vec ℤ n, Function.LeftInverse g f ∧
        ∀ z t, B *ᵥ g (z,t) = z - (v ⬝ᵥ z - d*t) • Pi.single j (v j) by
    obtain ⟨j,hj⟩ := unit v hv tv
    exact ⟨(this j hj).1, ⟨j,hj⟩, fun k hk ↦ (this k hk).2⟩
  intro j hj
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi' : |u i| = 1 := le_antisymm (tu i) (Int.add_one_le_of_lt (abs_pos.mpr hi))
  have h : LatticeRow B v d j := ⟨hd, hb, hj, divides rfl hd hb hi' he⟩
  let g : (Vec ℤ n × ℤ) →ₗ[ℤ] Vec ℤ n :=
    { toFun := fun z ↦ restore B v d j z.1 z.2
      map_add' := by
        rintro ⟨x, t⟩ ⟨y, s⟩
        change restore _ _ _ _ (x + y) (t+s) = _
        unfold restore
        rw [← mulVec_add]
        congr 1
        ext k
        by_cases e : k = j <;> simp [e]
      map_smul' := by
        rintro c ⟨x, t⟩
        change restore _ _ _ _ (c • x) (c • t) = c • restore _ _ _ _ x t
        unfold restore
        rw [← mulVec_smul]
        congr 1
        ext k
        by_cases e : k = j <;> simp [e] }
  have hleft : Function.LeftInverse g f := by
    intro x
    change restore B v d j _ ((v ⬝ᵥ (B *ᵥ x)) / d) = x
    rw [h.action, Int.mul_ediv_cancel_left _ hd.ne', h.roundtrip]
  refine ⟨⟨fun x _ ↦ ?_, hleft.injective.injOn, ?_⟩, g, hleft, h.correction⟩
  · change v ⬝ᵥ (B *ᵥ x) = d * ((v ⬝ᵥ (B *ᵥ x)) / d)
    rw [h.action, Int.mul_ediv_cancel_left _ hd.ne']
  · rintro ⟨z, t⟩ hz
    change v ⬝ᵥ z = d * t at hz
    refine ⟨restore B v d j z t, Set.mem_univ _, ?_⟩
    simp only [f, h.recover hz, hz, Int.mul_ediv_cancel_left _ hd.ne']

end GroupOptimization.GroupConstrainedIP
