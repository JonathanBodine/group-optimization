import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import GroupOptimization.Affine.Symbolic
import GroupOptimization.GroupConstrainedIP.RankOneChange

/-!
# Theorem 15.5. A restriction on all minors

The numerical program tests total unimodularity first. It sends TU inputs
directly to Theorem 13.1. Otherwise Claim I.A guarantees that a search from
one nonternary entry recovers two TU endpoints for Proposition 15.4.
The polynomial program obtains those endpoints from the two coefficient arrays.
Both conversions preserve the dimension parameter and are independent of the group.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- The numerical hypothesis of Theorem 15.5. The parameter is existential.
Repeated indices only contribute zero minors. -/
def AllInMinorSet (A : Matrix (Fin p) (Fin n) ℤ) : Prop :=
  ∃ a : ℤ, PermittedParameter a ∧
    ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n), InMinorSet a (A.submatrix I J).det

open Polynomial

/-- Polynomial form of Theorem 15.5. Here X denotes the indeterminate λ. -/
def PolynomialMinors (M : Matrix (Fin p) (Fin n) ℤ[X]) : Prop :=
  ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n),
    let f := (M.submatrix I J).det
    f = 0 ∨ f = 1 ∨ f = -1 ∨ f = X ∨ f = -X ∨ f = X + 1 ∨ f = -(X + 1) ∨
      f = 2 * X + 1 ∨ f = -(2 * X + 1)

/-- In Theorem 15.5 one-entry minors force affine entries. Store the constant matrix
with the intervals, then the linear coefficient matrix and evaluation point. -/
def polynomialInput (L : Labelling.{0} n) (c : Fractions n) (M : Matrix (Fin p) (Fin n) ℤ[X])
    (a : ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ) : Value :=
  .pair (boxInput L c (M.map fun f ↦ f.coeff 0) l u l' u')
    (.pair (Value.integerMatrix (M.map fun f ↦ f.coeff 1)) (.rat a))

open Polyhedra Certificates
open GroupOptimization.Affine (Allowed Alphabet Admissible leftOf rightOf line
  left_ternary right_ternary decompose_matrix coeffs Symbolic)
open scoped Classical

/-! ## Regularity and recovery of the endpoints -/

private theorem allMinorsRestriction_aux_deletion {A : Mat ℤ p n} (h : TotallyUnimodular A) :
    Near.RegularDeletion A 0 0 := by
  refine ⟨∅, ∅, ?_, ?_, regularRowsOfTU (h.submatrix _ _).one_fromRows⟩
  · exact (rank_le_card_width _).trans (by simp)
  · exact (rank_le_card_height _).trans (by simp)

private def allMinorsRestriction_aux_pass (A : Mat ℤ p n) (a : ℤ) :=
  let T := A.map (leftOf a)
  let U := A.map (rightOf a)
  (3 ≤ a ∧ A = line a T U ∧ (overQ (T-U)).rank ≤ 1) ∧
    TotallyUnimodular T ∧ TotallyUnimodular U

private theorem allMinorsRestriction_aux_recover {A : Mat ℤ p n} {a : ℤ}
    (ha : 3 ≤ a) (h : Alphabet a A) : allMinorsRestriction_aux_pass A a := by
  have he := decompose_matrix ha h
  obtain ⟨ht, hu, hr⟩ := recoveringTwoTUMatrices.1 a A _ _ ha h
    (fun i ↦ ⟨left_ternary A a i, right_ternary A a i⟩)
    (by simpa [line, smul_sub, add_smul, add_comm, add_sub_assoc] using he)
  exact ⟨⟨ha, he, hr⟩, ht, hu⟩

private theorem allMinorsRestriction_aux_candidates {A : Mat ℤ p n}
    (h : AllInMinorSet A) (hnt : ¬ TotallyUnimodular A) :
    (∃ i j, 1 < |A i j|) ∧ ∀ i j, 1 < |A i j| →
      let w := |A i j|
      allMinorsRestriction_aux_pass A w ∨ allMinorsRestriction_aux_pass A (w-1) ∨
        allMinorsRestriction_aux_pass A ((w-1)/2) := by
  obtain ⟨b, hb, h⟩ := h
  have had : Admissible b := by simpa [PermittedParameter, Admissible] using hb
  obtain ⟨a, ha, he⟩ := had.normalize
  have hm : Alphabet a A := fun k I J ↦ (he _).mpr (h k I J)
  constructor
  · by_contra! ht
    obtain ⟨k, I, J, hv⟩ := recoveringTwoTUMatrices.2 A ht hnt
    exact hm.noTwo ha k I J hv
  intro i j hw w
  have hx := hm.entries i j
  have hc : 3 ≤ a ∧ (a = w ∨ a = w-1 ∨ a = (w-1)/2) := by
    unfold Allowed at hx
    unfold w
    simp only [← Int.natCast_natAbs] at hx hw ⊢
    omega
  have hp := allMinorsRestriction_aux_recover hc.1 hm
  rcases hc.2 with h | h | h
  · exact .inl (h ▸ hp)
  · exact .inr (.inl (h ▸ hp))
  · exact .inr (.inr (h ▸ hp))

/-- The values of every minor at zero and minus one are ternary. For each
two-by-two minor its second difference at −1, 0, 1 is twice the determinant
of the corresponding block of the difference of the endpoints. -/
private theorem allMinorsRestriction_aux_symbolic {M : Mat ℤ[X] p n} (h : Symbolic M) :
    let T := coeffs M 0
    let U := T - coeffs M 1
    TotallyUnimodular T ∧ TotallyUnimodular U ∧ (overQ (T-U)).rank ≤ 1 := by
  intro T U
  have ht : TotallyUnimodular (M.map (eval 0)) := by
    intro k I J _ _
    exact (sign_iff_abs_le _).mpr ((h.alphabet 0 k I J).unit)
  have hu : TotallyUnimodular (M.map (eval (-1))) := by
    intro k I J _ _
    have hf := GroupOptimization.Affine.allowed_reflect 0 ((M.map (eval (-1))).submatrix I J).det
    rw [sub_zero] at hf
    exact (sign_iff_abs_le _).mpr (hf.mp (h.alphabet (-1) k I J)).unit
  rw [h.line] at ht hu
  simp [line, ← sub_eq_add_neg] at ht hu
  refine ⟨ht, hu, GroupOptimization.Affine.Cross.rank ?_⟩
  intro i j r c
  let I := ![i, r]
  let J := ![j, c]
  let f := (M.submatrix I J).det
  have he (a : ℤ) :
      (line a (T.submatrix I J) (U.submatrix I J)).det = f.coeff 0 + a * f.coeff 1 := by
    rw [← (h 2 I J).eval_exact a, ← GroupOptimization.Affine.line_sub]
    change ((line a (coeffs M 0) (coeffs M 0 - coeffs M 1)).submatrix I J).det = _
    rw [← h.line]
    exact ((evalRingHom a).map_det (M.submatrix I J)).symm
  have hz : (T.submatrix I J - U.submatrix I J).det = 0 := by
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he (-1)
    simp only [GroupOptimization.Affine.det_line_two, GroupOptimization.Affine.atParam]
      at h₀ h₁ h₂
    linarith
  rw [det_fin_two, sub_eq_zero] at hz
  exact hz

/-! ## Testing and decoding candidate parameters -/

section Programs

variable {Ω : Type*} {E : Env Ω} {rows cols : Ω → ℕ}
  {A T U : ∀ i, Mat ℤ (rows i) (cols i)} {a x : Ω → ℤ}

/-- Run the TU test on an array already computed, retaining its column count even
when the row set is empty. -/
private theorem allMinorsRestriction_aux_test
    (hn : Act E (fun i ↦ .idx (cols i)))
    (hA : Act E (fun i ↦ .integerMatrix (A i))) :
    Act E (fun i ↦ .bit (decide (TotallyUnimodular (A i)))) := by
  obtain ⟨q, d, e, solve⟩ := testingTotalUnimodularity
  obtain ⟨_, args⟩ := hn.pair hA
  let src := fun i ↦ Value.pair (.idx (cols i)) (.integerMatrix (A i))
  have hsize : Time E.N (fun i ↦ rows i + cols i) := by
    refine args.out.1.mono fun i ↦ ?_
    simp only [Value.words, Value.integerMatrix]
    omega
  have run (i : Ω) : ∃ t, IExec q (src i) t (.bit (decide (TotallyUnimodular (A i)))) ∧
      t.time ≤ (rows i + cols i + 2)^d ∧
      t.bits ≤ (rows i + cols i + (src i).width + 2)^e := by
    obtain ⟨t, _, ht, _, hd, he, b, rfl, hb⟩ := solve (A i)
    have eq : b = decide (TotallyUnimodular (A i)) := Bool.eq_iff_iff.mpr
      (hb.trans decide_eq_true_iff.symm)
    rw [← eq]
    exact ⟨t, ht, by simpa using hd, by simpa [src] using he⟩
  choose t ht hd he using run
  exact ⟨_, args.comp (q := q) ⟨t, ht, ((hsize.add (.const 2)).pow d).mono hd,
    (((hsize.of_time.add args.out.2).add (.const 2)).pow e).mono he⟩⟩

private theorem allMinorsRestriction_aux_and {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Act E (fun i ↦ .bit (decide (P i)))) (k : Act E (fun i ↦ .bit (decide (Q i)))) :
    Act E (fun i ↦ .bit (decide (P i ∧ Q i))) :=
  (h.pair k).reg .and .and (fun _ ↦ by simp [WithLiterals.Prim.eval])
    (fun _ ↦ by simp [Prim.eval])

private theorem allMinorsRestriction_aux_choose {P : Ω → Prop} [DecidablePred P]
    (f : Ω → ℤ → Value) {x y : Ω → ℤ}
    (h : Act E (fun i ↦ .bit (decide (P i)))) (yes : Act E (fun i ↦ f i (x i)))
    (no : Act E (fun i ↦ f i (y i))) :
    Act E (fun i ↦ f i (if P i then x i else y i)) := by
  obtain ⟨_, test⟩ := h
  refine Seed.Integral.split (E := E) (C := P)
    (a := fun i ↦ f i (if P i then x i else y i)) test ?_ ?_
  · obtain ⟨q, t, ht, hd, he⟩ := yes
    exact ⟨q, t ∘ Subtype.val, fun i ↦ by simp only [i.2, ite_true]; exact ht i.1,
      hd.pull Subtype.val, he.pull Subtype.val⟩
  · obtain ⟨q, t, ht, hd, he⟩ := no
    exact ⟨q, t ∘ Subtype.val, fun i ↦ by simp only [i.2, ite_false]; exact ht i.1,
      hd.pull Subtype.val, he.pull Subtype.val⟩

private theorem allMinorsRestriction_aux_sub
    (ht : SP E (fun i ↦ .mat (overQ (T i)))) (hu : SP E (fun i ↦ .mat (overQ (U i)))) :
    SP E (fun i ↦ .mat (overQ (T i - U i))) := by
  refine ht.len.vec fun _ l hi ↦ ?_
  have h := (ht.pull l).line hi
  have k := (hu.pull l).line hi
  refine h.len.vector fun _ r hj ↦ ?_
  exact (((h.pull r).entry hj).subQ ((k.pull r).entry hj)).congr fun _ ↦ by simp [overQ]

private theorem allMinorsRestriction_aux_sign (hx : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .rat (x i).sign) := by
  have he := hx.eqQ (Run.zeroQ E)
  have hn := hx.ltQ (Run.zeroQ E)
  refine (he.iteQ (Run.zeroQ E) (hn.iteQ (Run.oneQ E).negQ (Run.oneQ E))).congr fun i ↦ ?_
  simp [GroupOptimization.Affine.int_sign]

private theorem allMinorsRestriction_aux_decode
    (hA : SP E (fun i ↦ .mat (overQ (A i)))) (ha : SP E (fun i ↦ .rat (a i))) :
    SP E (fun i ↦ .mat (overQ ((A i).map (leftOf (a i))))) ∧
    SP E (fun i ↦ .mat (overQ ((A i).map (rightOf (a i))))) := by
  constructor
  · refine hA.len.vec fun _ l hi ↦ ?_
    have row := (hA.pull l).line hi
    refine row.len.vector fun F r hj ↦ ?_
    have hx : SP F (fun u ↦ .rat (A u.1.1 u.1.2 u.2)) := (row.pull r).entry hj
    have test := hx.absQ.eqQ (ha.pull (r.trans l))
    refine (test.iteQ (Run.zeroQ F) (allMinorsRestriction_aux_sign hx)).congr fun _ ↦ ?_
    simp [overQ, leftOf, ← Int.cast_abs]
  · refine hA.len.vec fun _ l hi ↦ ?_
    have row := (hA.pull l).line hi
    refine row.len.vector fun F r hj ↦ ?_
    have hx : SP F (fun u ↦ .rat (A u.1.1 u.1.2 u.2)) := (row.pull r).entry hj
    have s := allMinorsRestriction_aux_sign hx
    have he := hx.absQ.eqQ (Run.oneQ F)
    have hy := hx.absQ.eqQ ((ha.pull (r.trans l)).addQ (Run.oneQ F))
    refine (he.iteQ s (hy.iteQ (Run.zeroQ F) s.negQ)).congr fun _ ↦ ?_
    simp [overQ, rightOf, ← Int.cast_abs]
    norm_cast

private theorem allMinorsRestriction_aux_match
    (hA : SP E (fun i ↦ .mat (overQ (A i)))) (ha : SP E (fun i ↦ .rat (a i)))
    (ht : SP E (fun i ↦ .mat (overQ (T i)))) (hu : SP E (fun i ↦ .mat (overQ (U i)))) :
    SP E (fun i ↦ .bit (decide (A i = line (a i) (T i) (U i)))) := by
  have hd := allMinorsRestriction_aux_sub ht hu
  have he := hA.len.all (R := fun i j ↦ ∀ k, A i j k = line (a i) (T i) (U i) j k) ?_
  · exact he.iff fun _ ↦ ⟨Matrix.ext, fun h _ _ ↦ by rw [h]⟩
  intro _ l hi
  have row := (hA.pull l).line hi
  refine (row.len.all (R := fun i j ↦ A i.1 i.2 j = line (a i.1) (T i.1) (U i.1) i.2 j)
    fun _ r hj ↦ ?_).congr fun _ ↦ by congr 2
  have v := ((ht.pull l).line hi).pull r
  have w := ((hd.pull l).line hi).pull r
  exact (((row.pull r).entry hj).eqQ ((v.entry hj).addQ
    ((ha.pull (r.trans l)).mulQ (w.entry hj)))).iff fun _ ↦ by
      simp [overQ, line]
      norm_cast

private theorem allMinorsRestriction_aux_entry
    (hA : SP E (fun i ↦ .mat (overQ (A i)))) (hn : SP E (fun i ↦ .idx (cols i)))
    (h : ∀ i, ∃ j k, 1 < |A i j k|) :
    ∃ w : Ω → ℤ, SP E (fun i ↦ .rat (w i)) ∧
      ∀ i, ∃ j k, 1 < |A i j k| ∧ w i = |A i j k| := by
  have hi := hA.len.selectIndex (R := fun u i ↦ ∃ j, 1 < |A u i j|) h (by
    intro _ l hi
    have row := (hA.pull l).line hi
    refine (hn.pull l).any fun D r hj ↦ ?_
    exact ((Run.oneQ D).ltQ ((row.pull r).entry hj).absQ).iff fun _ ↦ by
      simp [overQ, ← Int.cast_abs]; norm_cast)
  have row := hA.line hi
  have hj := hn.selectIndex (R := fun u j ↦ 1 < |A u (pick (h u)) j|)
    (fun u ↦ pick_spec (h u)) (by
      intro D l hj
      exact ((Run.oneQ D).ltQ ((row.pull l).entry hj).absQ).iff fun _ ↦ by
        simp [overQ, ← Int.cast_abs]; norm_cast)
  refine ⟨fun u ↦ |A u (pick (h u)) (pick (pick_spec (h u)))|, ?_,
    fun u ↦ ⟨_, _, pick_spec (pick_spec (h u)), rfl⟩⟩
  exact (row.entry hj).absQ.congr fun _ ↦ by simp [overQ]

private def allMinorsRestriction_aux_pair (A : Mat ℤ p n) (a : ℤ) : Value :=
  .pair (.integerMatrix (A.map (leftOf a)))
    (.pair (.integerMatrix (A.map (rightOf a))) (.rat a))

/-- Check the proposed representation and its rank by exact arithmetic. The two
remaining bits come from Corollary B.2 applied to the two proposed endpoints. -/
private theorem allMinorsRestriction_aux_trial
    (hs : ∀ i, E.oracle i = silent) (init : ∀ {y}, ISP E y → Act E y)
    (hA : SP E (fun i ↦ .mat (overQ (A i)))) (hn : SP E (fun i ↦ .idx (cols i)))
    (ha : SP E (fun i ↦ .rat (a i))) :
    Act E (fun i ↦ .bit (decide (allMinorsRestriction_aux_pass (A i) (a i)))) ∧
      Act E (fun i ↦ allMinorsRestriction_aux_pair (A i) (a i)) := by
  obtain ⟨ht, hu⟩ := allMinorsRestriction_aux_decode hA ha
  have he := allMinorsRestriction_aux_match hA ha ht hu
  have hr := (allMinorsRestriction_aux_sub ht hu).matrixRank.le (Run.one E)
  have hb : SP E (fun i ↦ .bit (decide (3 ≤ a i))) :=
    ((Run.literalInt E 3).leQ ha).iff fun _ ↦ Int.cast_le
  have n := init (hn.integer hs)
  have t := allMinorsRestriction_aux_test n (init (ht.integer hs))
  have u := allMinorsRestriction_aux_test n (init (hu.integer hs))
  refine ⟨?_, init ((ht.both (hu.both ha)).integer hs)⟩
  have ok := allMinorsRestriction_aux_and (init ((hb.conj (he.conj hr)).integer hs))
    (allMinorsRestriction_aux_and t u)
  convert ok using 1
  funext i
  simp only [allMinorsRestriction_aux_pass]
  congr 2

/-- If both initial trials fail, the minor promise guarantees that the third
candidate passes. It can be used without another pair of TU tests. -/
private theorem allMinorsRestriction_aux_search
    (hs : ∀ i, E.oracle i = silent) (init : ∀ {y}, ISP E y → Act E y)
    (hA : SP E (fun i ↦ .mat (overQ (A i)))) (hn : SP E (fun i ↦ .idx (cols i)))
    (h : ∀ i, AllInMinorSet (A i)) (hnt : ∀ i, ¬ TotallyUnimodular (A i)) :
    ∃ a : Ω → ℤ, Act E (fun i ↦ allMinorsRestriction_aux_pair (A i) (a i)) ∧
      ∀ i, allMinorsRestriction_aux_pass (A i) (a i) := by
  have hc (i) := allMinorsRestriction_aux_candidates (h i) (hnt i)
  obtain ⟨w, hw, hw'⟩ := allMinorsRestriction_aux_entry hA hn fun i ↦ (hc i).1
  have hy := hw.subZ (Run.literalInt E 1)
  have hz := ISP.quotientZ hs hy (Run.literalInt E 2)
  obtain ⟨test₁, pair₁⟩ := allMinorsRestriction_aux_trial hs init hA hn hw
  obtain ⟨test₂, pair₂⟩ := allMinorsRestriction_aux_trial hs init hA hn hy
  have pair₃ : Act E (fun i ↦ allMinorsRestriction_aux_pair (A i) ((w i-1)/2)) := by
    refine init (hz.share hs fun _ l ha ↦ ?_)
    obtain ⟨ht, hu⟩ := allMinorsRestriction_aux_decode (hA.pull l) ha
    exact (ht.both (hu.both ha)).integer (l.silent hs)
  let f := fun i ↦ allMinorsRestriction_aux_pair (A i)
  have out := allMinorsRestriction_aux_choose f test₁ pair₁
    (allMinorsRestriction_aux_choose f test₂ pair₂ pair₃)
  refine ⟨_, out, fun i ↦ ?_⟩
  obtain ⟨j, k, hw, eq⟩ := hw' i
  have hpass := (hc i).2 j k hw
  dsimp only at hpass
  rw [← eq] at hpass
  split
  · assumption
  split
  · assumption
  exact (hpass.resolve_left ‹_›).resolve_left ‹_›

end Programs

/-! ## Preparing the inputs of the optimization routines -/

private structure allMinorsRestriction_aux_Box where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  c : Fractions n
  A : Mat ℤ p n
  l : Vec (Option ℤ) n
  u : Vec (Option ℤ) n
  lo : Vec (Option ℤ) p
  hi : Vec (Option ℤ) p

private def allMinorsRestriction_aux_size (I : allMinorsRestriction_aux_Box) :=
  I.p + I.n + I.L.m

private def allMinorsRestriction_aux_input (I : allMinorsRestriction_aux_Box) :=
  boxInput I.L I.c I.A I.l I.u I.lo I.hi

private def allMinorsRestriction_aux_request (I : allMinorsRestriction_aux_Box)
    (T U : Mat ℤ I.p I.n) (a : ℤ) : Value :=
  .pair (boxInput I.L I.c T I.l I.u I.lo I.hi) (.pair (.integerMatrix U) (.rat a))

private theorem allMinorsRestriction_aux_words :
    Time allMinorsRestriction_aux_size (fun I ↦ (allMinorsRestriction_aux_input I).words) := by
  have hp : Time allMinorsRestriction_aux_size (fun I ↦ I.p) :=
    Small.base.mono fun I ↦ by unfold allMinorsRestriction_aux_size; omega
  have hn : Time allMinorsRestriction_aux_size (fun I ↦ I.n) :=
    Small.base.mono fun I ↦ by unfold allMinorsRestriction_aux_size; omega
  have hm : Time allMinorsRestriction_aux_size (fun I ↦ I.L.m) :=
    Small.base.mono fun _ ↦ Nat.le_add_left ..
  have pair := fun {x y : allMinorsRestriction_aux_Box → ℕ}
      (a : Time allMinorsRestriction_aux_size x) (b : Time allMinorsRestriction_aux_size y) ↦
    (a.add b).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have v := pair hn hn
  have mat := ((hp.mul v).add hp).add (.const 1)
  have rows := ((hp.mul (.const 3)).add hp).add (.const 1)
  have cols := ((hn.mul (.const 3)).add hn).add (.const 1)
  have block := pair lab (pair mat (pair rows (pair rows (pair v v))))
  refine (pair block (pair cols cols)).mono fun I ↦ ?_
  have ma : (Value.integerMatrix I.A).words = I.p * (I.n + I.n + 1) + I.p + 1 :=
    Value.mat_words (overQ I.A)
  have ends {k : ℕ} (f : Fin k → Option ℤ) : (Value.ends f).words = k * 3 + k + 1 := by
    simp [Value.ends, Value.words, Value.endpoint]
  simp only [allMinorsRestriction_aux_input, boxInput, rowInput, Value.words, ma, ends,
    Value.fractions, Value.integerVector, Value.rats_words]
  have := labelWords I.L
  omega

private theorem allMinorsRestriction_aux_first :
    ∃ (q : ICode) (d e : ℕ), ∀ I : allMinorsRestriction_aux_Box,
      Runs q d e (allMinorsRestriction_aux_size I) (allMinorsRestriction_aux_input I)
        (fun z ↦ z = .bit (decide (TotallyUnimodular I.A))) := by
  let E := make _ _ allMinorsRestriction_aux_words
  have arg : Act E allMinorsRestriction_aux_input := Act.arg E rfl
  exact Act.finish (allMinorsRestriction_aux_test (A := fun I ↦ I.A)
    arg.snd.fst.len arg.fst.snd.fst) (fun _ ↦ rfl)

/-- Preserve all intervals, labels and costs when replacing the matrix by
the first endpoint and attaching the second endpoint and the parameter. -/
private theorem allMinorsRestriction_aux_numeric :
    ∃ (q : ICode) (d e : ℕ), ∀ I : allMinorsRestriction_aux_Box,
      AllInMinorSet I.A → ¬ TotallyUnimodular I.A →
      Runs q d e (allMinorsRestriction_aux_size I) (allMinorsRestriction_aux_input I)
        (fun z ↦ ∃ a, allMinorsRestriction_aux_pass I.A a ∧
          z = allMinorsRestriction_aux_request I (I.A.map (leftOf a)) (I.A.map (rightOf a)) a) := by
  let Ω := {I : allMinorsRestriction_aux_Box // AllInMinorSet I.A ∧ ¬ TotallyUnimodular I.A}
  let N := fun i : Ω ↦ allMinorsRestriction_aux_size i.val
  let src := fun i : Ω ↦ allMinorsRestriction_aux_input i.val
  let E := make N src (allMinorsRestriction_aux_words.pull Subtype.val)
  have arg : Act E src := Act.arg E rfl
  have pos (i : Ω) : 0 < i.val.n := by
    obtain ⟨_, j, _⟩ := (allMinorsRestriction_aux_candidates i.2.1 i.2.2).1
    exact j.pos
  have init : ∀ {y}, ISP E y → Act E y :=
    fun {_} ↦ Act.beginInteger (w := fun i ↦ i.val.c) arg arg.fst.snd.snd.snd.snd pos
  have input : SP E src := Run.arg E
  obtain ⟨a, pair, valid⟩ := allMinorsRestriction_aux_search (A := fun i ↦ i.val.A)
    (E := E) (fun _ ↦ rfl) init input.fst.snd.fst input.snd.fst.len
    (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  have out : Act E (fun i ↦ allMinorsRestriction_aux_request i.val
      (i.val.A.map (leftOf (a i))) (i.val.A.map (rightOf (a i))) (a i)) :=
    ((arg.fst.fst.pair (pair.fst.pair arg.fst.snd.snd)).pair arg.snd).pair pair.snd
  obtain ⟨q, d, e, run⟩ := Act.finish (accept := fun i : Ω ↦ fun z ↦
    ∃ b, allMinorsRestriction_aux_pass i.val.A b ∧ z = allMinorsRestriction_aux_request i.val
      (i.val.A.map (leftOf b)) (i.val.A.map (rightOf b)) b)
    out (fun i ↦ ⟨a i, valid i, rfl⟩)
  exact ⟨q, d, e, fun I h ht ↦ run ⟨I, h, ht⟩⟩

private structure allMinorsRestriction_aux_Pencil where
  I : allMinorsRestriction_aux_Box
  D : Mat ℤ I.p I.n
  a : ℤ

private def allMinorsRestriction_aux_coeffInput (x : allMinorsRestriction_aux_Pencil) :=
  allMinorsRestriction_aux_request x.I x.I.A x.D x.a

private theorem allMinorsRestriction_aux_coeffWords :
    Time (fun x : allMinorsRestriction_aux_Pencil ↦ allMinorsRestriction_aux_size x.I)
      (fun x ↦ (allMinorsRestriction_aux_coeffInput x).words) := by
  let N := fun x : allMinorsRestriction_aux_Pencil ↦ allMinorsRestriction_aux_size x.I
  have hp : Time N (fun x ↦ x.I.p) :=
    Small.base.mono fun x ↦ by unfold N allMinorsRestriction_aux_size; omega
  have hn : Time N (fun x ↦ x.I.n) :=
    Small.base.mono fun x ↦ by unfold N allMinorsRestriction_aux_size; omega
  have mat := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  have base := allMinorsRestriction_aux_words.pull allMinorsRestriction_aux_Pencil.I
  refine (base.add ((mat.add (.const 1)).add (.const 1)) |>.add (.const 1)).mono fun x ↦ ?_
  have eq : (Value.integerMatrix x.D).words = x.I.p * (x.I.n + x.I.n + 1) + x.I.p + 1 :=
    Value.mat_words (overQ x.D)
  simp only [allMinorsRestriction_aux_coeffInput, allMinorsRestriction_aux_request,
    allMinorsRestriction_aux_input, Value.words, eq, le_refl]

/-- Convert the two coefficient arrays into the two evaluations. For zero
columns both arrays and their difference agree, so the input already suffices. -/
private theorem allMinorsRestriction_aux_polynomial :
    ∃ (q : ICode) (d e : ℕ), ∀ x : allMinorsRestriction_aux_Pencil,
      Runs q d e (allMinorsRestriction_aux_size x.I) (allMinorsRestriction_aux_coeffInput x)
        (fun z ↦ z = allMinorsRestriction_aux_request x.I x.I.A (x.I.A - x.D) x.a) := by
  let E := make _ _ allMinorsRestriction_aux_coeffWords
  have arg : Act E allMinorsRestriction_aux_coeffInput := Act.arg E rfl
  have out : Act E (fun x ↦ allMinorsRestriction_aux_request x.I x.I.A (x.I.A - x.D) x.a) := by
    apply arg.fst.snd.fst.len.byZero
    · let D := E.on fun x ↦ x.I.n = 0
      have he (x : {x : allMinorsRestriction_aux_Pencil // x.I.n = 0}) :
          x.val.I.A - x.val.D = x.val.D := by
        ext i j
        have := j.isLt
        have := x.property
        omega
      simp only [he]
      exact Act.arg D rfl
    · let D := E.on fun x ↦ ¬ x.I.n = 0
      have input : Act D D.src := Act.arg D rfl
      have h : SP D (fun x ↦ allMinorsRestriction_aux_coeffInput x.val) := Run.arg D
      refine Act.begin (w := fun x ↦ x.val.I.c) (fun _ ↦ rfl) input input.fst.fst.snd.snd.snd.snd
        (fun x ↦ Nat.pos_of_ne_zero x.2) ?_
      have sub := allMinorsRestriction_aux_sub (T := fun x ↦ x.val.I.A) (U := fun x ↦ x.val.D)
        (E := D) h.fst.fst.snd.fst h.snd.fst
      exact h.fst.both (sub.both h.snd.snd)
  exact Act.finish out (fun _ ↦ rfl)

/-! ## Composition and cost bounds -/

/-- A bound with the same dimension parameter for a preprocessing run and the
solver it calls. Only the latter's register bound needs the intermediate width. -/
theorem composeRuns (d e f g : ℕ) :
    ∃ D E : ℕ, ∀ {q r : ICode} {s : ℕ} {x : Value} {P Q : Value → Prop},
      Runs q d e s x P → (∀ y, P y → Runs r f g s y Q) → Runs (.comp q r) D E s x Q := by
  have base : Time (id : ℕ → ℕ) id := Small.base
  have pow (k : ℕ) := (base.add (.const 2)).pow k
  obtain ⟨D, hd⟩ := Time.bound (((pow d).add (pow f)).add (.const 1))
  obtain ⟨E, he⟩ := Time.bound ((pow e).max (((base.add (pow e)).add (.const 2)).pow g))
  refine ⟨D, E, ?_⟩
  intro q r s x P Q h k
  obtain ⟨a, y, ha, ca, ta, ba, hy⟩ := h
  obtain ⟨b, z, hb, cb, tb, bb, hz⟩ := k y hy
  simp only [one_mul] at ta ba tb bb
  refine ⟨_, z, .comp ha hb, by simp [Cost.join, ca, cb], ?_, ?_, hz⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add ta tb) 1).trans (hd s)
  rw [one_mul]
  have hyb := (Seed.Euclidean.integer_sized ha).2.2.2.2.trans ba
  refine le_trans (max_le_max ba (bb.trans (Nat.pow_le_pow_left ?_ g))) (he (s + x.width))
  simp only [id_eq]
  omega

theorem branchRuns (d e f g j k : ℕ) :
    ∃ D E : ℕ, ∀ {q r t : ICode} {s : ℕ} {x : Value} {P : Prop} [Decidable P]
      {Q : Value → Prop}, Runs q d e s x (fun z ↦ z = .bit (decide P)) →
      (P → Runs r f g s x Q) → (¬ P → Runs t j k s x Q) →
      Runs (.branch q r t) D E s x Q := by
  have base : Time (id : ℕ → ℕ) id := Small.base
  have pow (a : ℕ) := (base.add (.const 2)).pow a
  obtain ⟨D, hd⟩ := Time.bound (((pow d).add ((pow f).max (pow j))).add (.const 1))
  obtain ⟨E, he⟩ := Time.bound ((pow e).max ((pow g).max (pow k)))
  refine ⟨D, E, ?_⟩
  intro q r t s x P inst Q test yes no
  obtain ⟨a, _, ha, ca, ta, ba, rfl⟩ := test
  simp only [one_mul] at ta ba
  by_cases hp : P
  · rw [decide_eq_true hp] at ha
    obtain ⟨b, z, hb, cb, tb, bb, hz⟩ := yes hp
    simp only [one_mul] at tb bb
    refine ⟨_, z, .branchT ha hb, by simp [Cost.join, ca, cb], ?_, ?_, hz⟩
    · rw [one_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add ta (le_max_of_le_left tb)) 1).trans (hd s)
    rw [one_mul]
    exact (max_le_max ba (le_max_of_le_left bb)).trans (he (s + x.width))
  · rw [decide_eq_false hp] at ha
    obtain ⟨b, z, hb, cb, tb, bb, hz⟩ := no hp
    simp only [one_mul] at tb bb
    refine ⟨_, z, .branchF ha hb, by simp [Cost.join, ca, cb], ?_, ?_, hz⟩
    · rw [one_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add ta (le_max_of_le_right tb)) 1).trans (hd s)
    rw [one_mul]
    exact (max_le_max ba (le_max_of_le_right bb)).trans (he (s + x.width))

/-- Theorem 15.5 (A restriction on all minors).
For fixed G, solve the interval problem in deterministic strongly polynomial time at arbitrary
rank when every minor lies in one allowed S(a), with a unknown. The polynomial version works at
every integer evaluation of the given matrix in λ. -/
theorem allMinorsRestriction :
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → AllInMinorSet A →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u')
          (BoxOptimum L c A l u l' u')) ∧
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (M : Matrix (Fin p) (Fin n) ℤ[X]) (a : ℤ)
        (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → PolynomialMinors M →
        Solves q d e (p + n + L.m) (polynomialInput L c M a l u l' u')
          (BoxOptimum L c (M.map (eval a)) l u l' u')) := by
  obtain ⟨rank, rankRun⟩ := (rankOneChange 1 0 0 1 1 le_rfl le_rfl le_rfl).2
  constructor
  · obtain ⟨tu, tuRun⟩ := regularityWithUnitRows 1 0 0 le_rfl
    obtain ⟨test, d₀, e₀, first⟩ := allMinorsRestriction_aux_first
    obtain ⟨prep, d₁, e₁, prepare⟩ := allMinorsRestriction_aux_numeric
    refine ⟨.branch test tu (.comp prep rank), fun G _ _ ↦ ?_⟩
    obtain ⟨d₂, e₂, r⟩ := rankRun G
    obtain ⟨d₃, e₃, t⟩ := tuRun G
    obtain ⟨d₄, e₄, comp⟩ := composeRuns d₁ e₁ d₂ e₂
    obtain ⟨d, e, branch⟩ := branchRuns d₀ e₀ d₃ e₃ d₄ e₄
    refine ⟨d, e, ?_⟩
    intro p n L c A l u l' u' iso h
    let I : allMinorsRestriction_aux_Box := ⟨p, n, L, c, A, l, u, l', u'⟩
    refine branch (first I) (fun ht ↦ t L c A l u l' u' iso (Affine.tu_all ht)
      (allMinorsRestriction_aux_deletion ht)) (fun hnt ↦ comp (prepare I h hnt) ?_)
    rintro _ ⟨a, ⟨⟨_, he, hr⟩, ht, hu⟩, rfl⟩
    have sol := r L c (A.map (leftOf a)) (A.map (rightOf a)) a l u l' u' iso
      (allMinorsRestriction_aux_deletion ht) (Affine.tu_all ht) (Affine.tu_all hu) hr
    change A = line a (A.map (leftOf a)) (A.map (rightOf a)) at he
    unfold line at he
    rw [← he] at sol
    exact sol
  · obtain ⟨prep, d₁, e₁, prepare⟩ := allMinorsRestriction_aux_polynomial
    refine ⟨.comp prep rank, fun G _ _ ↦ ?_⟩
    obtain ⟨d₂, e₂, r⟩ := rankRun G
    obtain ⟨d, e, comp⟩ := composeRuns d₁ e₁ d₂ e₂
    refine ⟨d, e, ?_⟩
    intro p n L c M a l u l' u' iso h
    let I : allMinorsRestriction_aux_Box := ⟨p, n, L, c, coeffs M 0, l, u, l', u'⟩
    have hm : Symbolic M := h
    obtain ⟨ht, hu, hr⟩ := allMinorsRestriction_aux_symbolic hm
    refine comp (prepare ⟨I, coeffs M 1, a⟩) ?_
    rintro _ rfl
    rw [hm.line a]
    exact r L c (coeffs M 0) (coeffs M 0 - coeffs M 1) a l u l' u' iso
      (allMinorsRestriction_aux_deletion ht) (Affine.tu_all ht) (Affine.tu_all hu) hr

end GroupConstrainedIP
end GroupOptimization
