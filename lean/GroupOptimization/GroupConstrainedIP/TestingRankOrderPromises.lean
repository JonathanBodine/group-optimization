import GroupOptimization.GroupConstrainedIP.Lemmas.Displays
import GroupOptimization.GroupConstrainedIP.TestingTotalUnimodularity

/-!
# Proposition 15.8. Testing the rank-order promises
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix Polyhedra
open scoped Classical
open GroupOptimization.Affine (Allowed Alphabet Admissible line leftOf rightOf)
open Certificates

/-! ### Matrix tests with computed arguments -/

section

variable {Ω : Type} {E : Env Ω} {P Q : Ω → Prop}

/-- The two units are available after a nonzero entry has been located. -/
private def testingRankOrderPromises_aux_Check (E : Env Ω) (P : Ω → Prop) : Prop :=
  ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) q
    (fun u ↦ .bit (decide (P u)))

private theorem testingRankOrderPromises_aux_Check.iff (h : testingRankOrderPromises_aux_Check E P)
    (he : ∀ u, P u ↔ Q u) : testingRankOrderPromises_aux_Check E Q := by
  rwa [show Q = P from funext fun u ↦ propext (he u).symm]

private theorem testingRankOrderPromises_aux_Check.restrict (h : testingRankOrderPromises_aux_Check E P) (R : Ω → Prop) :
    testingRankOrderPromises_aux_Check (E.on R) (fun u ↦ P u.1) := by
  obtain ⟨q,t,he,ht,hw⟩ := h
  exact ⟨q,t ∘ Subtype.val,fun u ↦ he u.1,ht.pull Subtype.val,hw.pull Subtype.val⟩

private theorem testingRankOrderPromises_aux_Check.split (h : testingRankOrderPromises_aux_Check E P)
    (yes : testingRankOrderPromises_aux_Check (E.on P) (fun u ↦ Q u.1))
    (no : testingRankOrderPromises_aux_Check (E.on fun u ↦ ¬ P u) (fun u ↦ Q u.1)) :
    testingRankOrderPromises_aux_Check E Q := by
  obtain ⟨_,test⟩ := h
  exact Seed.Integral.split (E := E) (C := P) (a := fun u ↦ .bit (decide (Q u))) test yes no

private theorem testingRankOrderPromises_aux_constant (E : Env Ω) (b : Bool)
    (h : ∀ u, b = true ↔ P u) : testingRankOrderPromises_aux_Check E P := by
  let D : Env Ω := { E with oracle := fun _ ↦ silent }
  have k : SP D (fun _ ↦ .bit b) := by cases b; exact Run.no D; exact Run.yes D
  exact Seed.Integral.simulated ((k.integer (fun _ ↦ rfl)).congr fun u ↦
    congrArg Value.bit (Bool.eq_iff_iff.mpr ((h u).trans decide_eq_true_iff.symm)))

private theorem testingRankOrderPromises_aux_Check.conj
    (h : testingRankOrderPromises_aux_Check E P) (k : testingRankOrderPromises_aux_Check E Q) :
    testingRankOrderPromises_aux_Check E (fun u ↦ P u ∧ Q u) :=
  h.split ((k.restrict P).iff fun u ↦ by simp [u.2])
    (testingRankOrderPromises_aux_constant _ false fun u ↦ by simp [u.2])

private theorem testingRankOrderPromises_aux_Check.disj
    (h : testingRankOrderPromises_aux_Check E P) (k : testingRankOrderPromises_aux_Check E Q) :
    testingRankOrderPromises_aux_Check E (fun u ↦ P u ∨ Q u) :=
  h.split (testingRankOrderPromises_aux_constant _ true fun u ↦ by simp [u.2])
    ((k.restrict fun u ↦ ¬ P u).iff fun u ↦ by simp [u.2])

private theorem testingRankOrderPromises_aux_Check.branch (h : testingRankOrderPromises_aux_Check E P)
    (yes : ∀ D : Env {u // P u}, Lift D E Subtype.val → testingRankOrderPromises_aux_Check D (fun u ↦ Q u.1))
    (no : ∀ D : Env {u // ¬ P u}, Lift D E Subtype.val → testingRankOrderPromises_aux_Check D (fun u ↦ Q u.1)) :
    testingRankOrderPromises_aux_Check E Q := by
  exact h.split (yes _ (E.on_lift P)) (no _ (E.on_lift _))

private theorem testingRankOrderPromises_aux_check (hs : ∀ u, E.oracle u = silent)
    [DecidablePred P] (h : SP E (fun u ↦ .bit (decide (P u)))) :
    testingRankOrderPromises_aux_Check E P := by
  apply Seed.Integral.simulated
  exact (h.integer hs).congr fun _ ↦ by congr 2

private theorem testingRankOrderPromises_aux_share {x : Ω → Value} (hs : ∀ u, E.oracle u = silent)
    (h : ISP E x) (body : ∀ D : Env Ω, Lift D E id → SP D x → testingRankOrderPromises_aux_Check D P) :
    testingRankOrderPromises_aux_Check E P := by
  let z := fun u ↦ Value.pair (E.src u) (x u)
  have hpair := ((Run.arg E).integer hs).pair h
  let D : Env Ω := ⟨E.oracle,E.N,z,E.pre,hpair.words,hpair.width⟩
  have hi : SP D z := Run.arg D
  obtain ⟨_,endRun⟩ := body D ⟨fun _ ↦ rfl,rfl,fun _ _ t ↦ t,hi.fst⟩ hi.snd
  have seed : SP E (fun _ ↦ Seed.seed true) := (Run.one E).both (Run.oneQ E)
  obtain ⟨_,start⟩ := Seed.Integral.simulated ((seed.integer hs).pair hpair)
  exact ⟨_,start.comp endRun⟩

variable {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}

/-- Invoke Corollary B.2 on the actual array, including its column count. -/
private theorem testingRankOrderPromises_aux_tu (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    testingRankOrderPromises_aux_Check E (fun u ↦ TotallyUnimodular (A u)) := by
  obtain ⟨q,d,e,solve⟩ := testingTotalUnimodularity
  obtain ⟨_,args⟩ := Seed.Integral.simulated ((hn.both ha).integer hs)
  let src := fun u ↦ Value.pair (.idx (n u)) (.integerMatrix (A u))
  have hsize : Time E.N (fun u ↦ p u + n u) := by
    refine args.out.1.mono fun u ↦ ?_
    simp only [Value.words,Value.mat]
    omega
  have run (u : Ω) : ∃ t, IExec q (src u) t (.bit (decide (TotallyUnimodular (A u)))) ∧
      t.time ≤ (p u + n u + 2)^d ∧ t.bits ≤ (p u + n u + (src u).width + 2)^e := by
    obtain ⟨t,_,ht,_,hd,he,b,rfl,hb⟩ := solve (A u)
    have eq : b = decide (TotallyUnimodular (A u)) :=
      Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)
    rw [← eq]
    exact ⟨t,ht,by simpa using hd,by simpa [src] using he⟩
  choose t ht hd he using run
  exact ⟨_,args.comp (q := q) ⟨t,ht,((hsize.add (.const 2)).pow d).mono hd,
    (((hsize.of_time.add args.out.2).add (.const 2)).pow e).mono he⟩⟩

private theorem testingRankOrderPromises_aux_search {R : ∀ u, Fin (p u) → Fin (n u) → Prop}
    [∀ u i, DecidablePred (R u i)]
    (hp : SP E (fun u ↦ .idx (p u))) (hn : SP E (fun u ↦ .idx (n u)))
    (test : ∀ ⦃V : Type⦄ ⦃F : Env V⦄ ⦃π : V → Ω⦄, Lift F E π →
      ∀ (i : ∀ v, Fin (p (π v))) (j : ∀ v, Fin (n (π v))),
        SP F (fun v ↦ .idx (i v).val) → SP F (fun v ↦ .idx (j v).val) →
        SP F (fun v ↦ .bit (decide (R (π v) (i v) (j v))))) :
    SP E (fun u ↦ .bit (decide (∃ i j, R u i j))) ∧
    (∀ _ : ∀ u, ∃ i j, R u i j,
      ∃ (i : ∀ u, Fin (p u)) (j : ∀ u, Fin (n u)),
        SP E (fun u ↦ .idx (i u).val) ∧ SP E (fun u ↦ .idx (j u).val) ∧
        ∀ u, R u (i u) (j u)) := by
  constructor
  · exact hp.any (R := fun u i ↦ ∃ j, R u i j) fun _ l hi ↦
      (hn.pull l).any fun _ b hj ↦ test (b.trans l) _ _ (hi.pull b) hj
  intro h
  have hi := hp.selectIndex (R := fun u i ↦ ∃ j, R u i j) h fun _ l hi ↦
    (hn.pull l).any fun _ b hj ↦ test (b.trans l) _ _ (hi.pull b) hj
  have hj := hn.selectIndex (R := fun u ↦ R u (Machine.pick (h u)))
    (fun u ↦ pick_spec (h u)) fun _ l hj ↦ test l _ _ (hi.pull l) hj
  exact ⟨_,_,hi,hj,fun u ↦ pick_spec (pick_spec (h u))⟩

private theorem testingRankOrderPromises_aux_matrixEq {B : ∀ u, Mat ℤ (p u) (n u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ .bit (decide (A u = B u))) := by
  refine (ha.len.all (R := fun u i ↦ ∀ j, A u i j = B u i j) ?_).iff fun _ ↦ Matrix.ext_iff
  intro D l hi
  have x := (ha.pull l).line hi
  have y := (hb.pull l).line hi
  refine (x.len.all (R := fun u j ↦ A u.1 u.2 j = B u.1 u.2 j) ?_).congr fun _ ↦ by congr 2
  intro F r hj
  exact (((x.pull r).entry hj).eqQ ((y.pull r).entry hj)).iff fun _ ↦ Int.cast_inj

end

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A B : ∀ u, Mat ℤ (p u) (n u)}
  {x a b : Ω → ℤ}

private theorem testingRankOrderPromises_aux_sign (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .rat (x u).sign) := by
  refine ((hx.eqQ (Run.zeroQ E)).iteQ (Run.zeroQ E)
    ((hx.ltQ (Run.zeroQ E)).iteQ (Run.oneQ E).negQ (Run.oneQ E))).congr fun _ ↦ ?_
  simp [Affine.int_sign]

private theorem testingRankOrderPromises_aux_map {f : Ω → ℤ → ℤ}
    (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (body : ∀ ⦃V : Type⦄ ⦃D : Env V⦄ ⦃π : V → Ω⦄ ⦃t : V → ℤ⦄,
      Lift D E π → SP D (fun u ↦ .rat (t u)) →
        SP D (fun u ↦ .rat (f (π u) (t u)))) :
    SP E (fun u ↦ .mat (overQ ((A u).map (f u)))) := by
  refine ha.len.vec fun _ l hi ↦ ?_
  have hr := (ha.pull l).line hi
  refine hr.len.vector fun _ b hj ↦ ?_
  exact body (b.trans l) ((hr.pull b).entry hj)

private theorem testingRankOrderPromises_aux_left (ha : SP E (fun u ↦ .rat (a u))) (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .rat (leftOf (a u) (x u))) := by
  refine ((hx.absQ.eqQ ha).iteQ (Run.zeroQ E) (testingRankOrderPromises_aux_sign hx)).congr fun _ ↦ ?_
  simp [leftOf,← Int.cast_abs]

private theorem testingRankOrderPromises_aux_right (ha : SP E (fun u ↦ .rat (a u))) (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .rat (rightOf (a u) (x u))) := by
  have ht := testingRankOrderPromises_aux_sign hx
  refine ((hx.absQ.eqQ (Run.oneQ E)).iteQ ht
    ((hx.absQ.eqQ (ha.addQ (Run.oneQ E))).iteQ (Run.zeroQ E) ht.negQ)).congr fun _ ↦ ?_
  simp [rightOf,← Int.cast_abs]
  norm_cast

private theorem testingRankOrderPromises_aux_sub (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hB : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ .mat (overQ (A u - B u))) := by
  refine hA.len.vec fun _ l hi ↦ ?_
  have hr := (hA.pull l).line hi
  have ht := (hB.pull l).line hi
  refine hr.len.vector fun _ r hj ↦ ?_
  exact (((hr.pull r).entry hj).subQ ((ht.pull r).entry hj)).congr fun _ ↦ by simp [overQ]

private theorem testingRankOrderPromises_aux_sum (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hB : SP E (fun u ↦ .mat (overQ (B u))))
    (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .mat (overQ (a u • A u + b u • B u))) := by
  refine hA.len.vec fun _ l hi ↦ ?_
  exact ((ha.pull l).timesHeights ((hA.pull l).line hi)).addHeights
    ((hb.pull l).timesHeights ((hB.pull l).line hi))

private theorem testingRankOrderPromises_aux_numerator {r : ∀ u, Fin (n u) → Fin (p u)}
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun i ↦ (r u i).val))
    (hne : ∀ u, ((A u).submatrix (r u) id).det ≠ 0) :
    SP E (fun u ↦ .rat (|((A u).submatrix (r u) id).det| : ℤ)) ∧
      SP E (fun u ↦ .mat (overQ (Affine.numerator (A u) (r u)))) := by
  have hB : SP E (fun u ↦ .mat (overQ ((A u).submatrix (r u) id))) := hA.pickRows hr
  have hd : SP E (fun u ↦ .rat (|((A u).submatrix (r u) id).det| : ℤ)) :=
    hB.determinant.absQ.congr fun _ ↦ by rw [← Lattice.Inverse.detCast,Int.cast_abs]
  have inv := hB.invertQ fun u ↦ by
    rw [← Lattice.Inverse.detCast]
    exact Int.cast_ne_zero.mpr (hne u)
  have hm : SP E (fun u ↦ .mat (Affine.normalized (A u) (r u))) :=
    hA.len.vec fun _ l hi ↦ (hr.len.pull l).vector fun _ t hj ↦
      (((hA.pull l).line hi).pull t).dot ((inv.pull (t.trans l)).matrixColumn hj)
  exact ⟨hd,(hm.matrixScale hd).congr fun u ↦ congrArg Value.mat
    (Affine.numerator_cast (abs_ne_zero.mpr (hne u)) rfl).symm⟩

/-- Check the entrywise equality and the rank of the difference, then test the
two decoded matrices. Claim I.A supplies necessity for both TU tests. -/
private theorem testingRankOrderPromises_aux_trial (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .rat (a u))) :
    testingRankOrderPromises_aux_Check E (fun u ↦ 3 ≤ a u ∧ Alphabet (a u) (A u)) := by
  have ht := testingRankOrderPromises_aux_map (f := fun u ↦ leftOf (a u)) hA fun _ _ _ _ l hx ↦ testingRankOrderPromises_aux_left (ha.pull l) hx
  have hu := testingRankOrderPromises_aux_map (f := fun u ↦ rightOf (a u)) hA fun _ _ _ _ l hx ↦ testingRankOrderPromises_aux_right (ha.pull l) hx
  have hd := testingRankOrderPromises_aux_sub ht hu
  have hl : SP E (fun u ↦ .mat (overQ (line (a u) ((A u).map (leftOf (a u)))
      ((A u).map (rightOf (a u)))))) := by
    refine (testingRankOrderPromises_aux_sum ht hd (Run.literalInt E 1) ha).congr fun _ ↦ ?_
    rw [one_smul]; rfl
  have hg := ((Run.literalInt E 3).leQ ha).iff (B := fun u ↦ 3 ≤ a u) fun _ ↦ Int.cast_le
  have h := testingRankOrderPromises_aux_check hs (hg.conj ((testingRankOrderPromises_aux_matrixEq hA hl).conj (hd.matrixRank.le (Run.one E))))
  refine (h.conj ((testingRankOrderPromises_aux_tu hs ht hn).conj (testingRankOrderPromises_aux_tu hs hu hn))).iff fun u ↦ ?_
  constructor
  · rintro ⟨⟨h₁,he,hr⟩,h₂,h₃⟩
    exact ⟨h₁,he.symm ▸ GroupOptimization.Affine.line_alphabet h₂ h₃
      (GroupOptimization.Affine.Cross.of_rank hr) _⟩
  rintro ⟨h₁,hm⟩
  have he := GroupOptimization.Affine.decompose_matrix h₁ hm
  obtain ⟨h₂,h₃,hr⟩ := recoveringTwoTUMatrices.1 (a u) (A u) _ _ h₁ hm
    (fun i ↦ ⟨GroupOptimization.Affine.left_ternary (A u) (a u) i,
      GroupOptimization.Affine.right_ternary (A u) (a u) i⟩)
    (by simpa [line, smul_sub, add_smul, add_comm, add_sub_assoc] using he)
  exact ⟨⟨h₁,he,hr⟩,h₂,h₃⟩

private def testingRankOrderPromises_aux_Unknown {p n : ℕ} (A : Mat ℤ p n) :=
  ∃ a, 3 ≤ a ∧ Alphabet a A

private theorem testingRankOrderPromises_aux_large (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .bit (decide (∃ i j, 1 < |A u i j|))) ∧
      ((∀ u, ∃ i j, 1 < |A u i j|) →
        ∃ (i : ∀ u, Fin (p u)) (j : ∀ u, Fin (n u)),
          SP E (fun u ↦ .idx (i u).val) ∧ SP E (fun u ↦ .idx (j u).val) ∧
          ∀ u, 1 < |A u (i u) (j u)|) :=
  testingRankOrderPromises_aux_search (R := fun u i j ↦ 1 < |A u i j|) ha.len hn (by
    intro V D π l i j hi hj
    have hx := (((ha.pull l).line hi).entry hj).absQ
    exact ((Run.oneQ D).ltQ hx).iff fun _ ↦ by simp [overQ,← Int.cast_abs]; norm_cast)

private theorem testingRankOrderPromises_aux_unit (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Unknown (A u)) := by
  refine (testingRankOrderPromises_aux_check hs (testingRankOrderPromises_aux_large hA hn).1).branch ?_ ?_
  · intro D l
    obtain ⟨i,j,hi,hj,hw⟩ := (testingRankOrderPromises_aux_large (hA.pull l) (hn.pull l)).2 fun u ↦ u.2
    have hx : SP D (fun u ↦ .rat (|A u.1 (i u) (j u)| : ℤ)) :=
      (((hA.pull l).line hi).entry hj).absQ.congr fun _ ↦ by simp [overQ]
    have hy := hx.subZ (Run.literalInt _ 1)
    refine testingRankOrderPromises_aux_share (l.silent hs) (ISP.quotientZ (l.silent hs) hy (Run.literalInt D 2)) ?_
    intro F r hz
    have t {a : {u // ∃ i j, 1 < |A u i j|} → ℤ} :=
      testingRankOrderPromises_aux_trial (a := a) ((r.trans l).silent hs)
        (hA.pull (r.trans l)) (hn.pull (r.trans l))
    have even := testingRankOrderPromises_aux_check ((r.trans l).silent hs)
      ((hy.pull r).eqQ (hz.addQ hz))
    refine ((t (hx.pull r)).disj ((t (hy.pull r)).disj (even.conj (t hz)))).iff fun u ↦ ?_
    constructor
    · rintro (h|h|⟨_,h⟩) <;> exact ⟨_,h⟩
    rintro ⟨a,ha,h⟩
    have hv := h.entries (i u) (j u)
    have e := hw u
    have hc : a = |A u.1 (i u) (j u)| ∨ a = |A u.1 (i u) (j u)| - 1 ∨
        (a = (|A u.1 (i u) (j u)| - 1)/2 ∧ |A u.1 (i u) (j u)| - 1 = a + a) := by
      unfold Allowed at hv
      simp only [← Int.natCast_natAbs] at hv e ⊢
      omega
    rcases hc with rfl|rfl|⟨rfl,he⟩
    · exact .inl ⟨ha,h⟩
    · exact .inr (.inl ⟨ha,h⟩)
    · exact .inr (.inr ⟨by rw [← Int.cast_add,← he]; rfl,ha,h⟩)
  intro D l
  refine (testingRankOrderPromises_aux_tu (l.silent hs) (hA.pull l) (hn.pull l)).iff fun u ↦ ?_
  constructor
  · intro h
    refine ⟨3,le_rfl,fun k I J ↦ ?_⟩
    have he := Affine.tu_minor h I J
    unfold Allowed
    simp only [← Int.natCast_natAbs] at he ⊢
    omega
  rintro ⟨a,ha,h⟩
  by_contra ht
  obtain ⟨k,I,J,hv⟩ := recoveringTwoTUMatrices.2 (A u.1)
    (fun i j ↦ le_of_not_gt fun he ↦ u.2 ⟨i,j,he⟩) ht
  exact h.noTwo (.inr ha) k I J hv

end

/-! ### Basis coordinates and the single-magnitude test -/

section

variable {p n s : ℕ} {A : Mat ℤ p n} {r : Fin n → Fin p} {d a : ℤ}

private def testingRankOrderPromises_aux_Full (A : Mat ℤ p n) :=
  (∀ m : ℤ, (∀ I : Fin n → Fin p, m ∣ (A.submatrix I id).det) → m ∣ 1) ∧
  ∃ a : ℤ, 3 ≤ a ∧ ∀ I : Fin n → Fin p, Allowed a (A.submatrix I id).det

private def testingRankOrderPromises_aux_Uniform (A : Mat ℤ p n) (d : ℤ) :=
  ∀ I : Fin n → Fin p, (A.submatrix I id).det ≠ 0 → |(A.submatrix I id).det| = d

private theorem testingRankOrderPromises_aux_coprime {x y : ℤ} (hx : Allowed a x) (hy : Allowed a y)
    (h : x ≠ 0) (k : y ≠ 0) (ne : |x| ≠ |y|) : IsCoprime x y := by
  have hp : IsCoprime |x| |y| := by
    have cases' : |x| = 1 ∨ |y| = 1 ∨ |x|-|y| = 1 ∨ |y|-|x| = 1 ∨
        |x|-2*|y| = 1 ∨ 2*|y|-|x| = 1 ∨ |y|-2*|x| = 1 ∨ 2*|x|-|y| = 1 := by
      simp only [Allowed,← Int.natCast_natAbs] at hx hy ne ⊢
      omega
    rcases cases' with t|t|t|t|t|t|t|t
    · exact ⟨1,0,by linear_combination t⟩
    · exact ⟨0,1,by linear_combination t⟩
    · exact ⟨1,-1,by linear_combination t⟩
    · exact ⟨-1,1,by linear_combination t⟩
    · exact ⟨1,-2,by linear_combination t⟩
    · exact ⟨-1,2,by linear_combination t⟩
    · exact ⟨-2,1,by linear_combination t⟩
    · exact ⟨2,-1,by linear_combination t⟩
  obtain ⟨c,b,he⟩ := hp
  exact ⟨c*x.sign,b*y.sign,by rw [mul_assoc,mul_assoc b,Int.sign_mul_self,
    Int.sign_mul_self,Int.natCast_natAbs,Int.natCast_natAbs,he]⟩

private theorem testingRankOrderPromises_aux_primitive (hr : (overQ A).rank = s) :
    Primitive A ↔ ∀ m : ℤ, (∀ (I : Fin s → Fin p) (J : Fin s → Fin n),
      m ∣ (A.submatrix I J).det) → m ∣ 1 := by
  unfold Primitive
  rw [hr]
  constructor
  · intro h m hm
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_one,← h]
    exact Finset.dvd_gcd fun _ _ ↦ Int.natAbs_dvd_natAbs.mpr (hm _ _)
  intro h
  let g := Finset.univ.gcd (fun IJ : (Fin s → Fin p) × (Fin s → Fin n) ↦
    (A.submatrix IJ.1 IJ.2).det.natAbs)
  have hd : (g : ℤ) ∣ 1 := h g fun I J ↦ by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd (Finset.mem_univ (I,J))
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_one] at hd
  exact Nat.eq_one_of_dvd_one hd

private theorem testingRankOrderPromises_aux_rank (h : (A.submatrix r id).det ≠ 0) : (overQ A).rank = n := by
  have hh : ((overQ A).submatrix r id).det ≠ 0 := by
    change (overQ (A.submatrix r id)).det ≠ 0
    rw [← Lattice.Inverse.detCast]
    exact Int.cast_ne_zero.mpr h
  have ht := rank_submatrix_le (overQ A) r id
  rw [rank_of_det_ne_zero hh,Fintype.card_fin] at ht
  exact le_antisymm ((rank_le_card_width _).trans (by simp)) ht

private theorem testingRankOrderPromises_aux_den (hd : |(A.submatrix r id).det| = d) :
    Affine.numerator A r * A.submatrix r id = d • A := by
  unfold Affine.numerator
  dsimp only
  rw [Matrix.mul_assoc,Matrix.smul_mul,adjugate_mul,smul_smul,Int.sign_mul_self,
    Int.natCast_natAbs,hd,Matrix.mul_smul,Matrix.mul_one]

private theorem testingRankOrderPromises_aux_exchange (hr : (A.submatrix r id).det ≠ 0) (i : Fin p) (j : Fin n) :
    |(A.submatrix (Function.update r j i) id).det| = |Affine.numerator A r i j| := by
  rw [Affine.entry_minor,abs_mul]
  rw [← Int.natCast_natAbs (n := (A.submatrix r id).det.sign), Int.natAbs_sign]
  simp [hr]

private theorem testingRankOrderPromises_aux_product {Y : Mat ℤ p n} (hd : 0 < d)
    (hb : |(A.submatrix r id).det| = d) (he : Affine.numerator A r = d • Y) :
    Y * A.submatrix r id = A ∧ Y.submatrix r id = 1 ∧
    ∀ I : Fin n → Fin p, |(A.submatrix I id).det| = |(Y.submatrix I id).det| * d := by
  have h := testingRankOrderPromises_aux_den hb
  rw [he,Matrix.smul_mul] at h
  have hf := smul_right_injective _ hd.ne' h
  refine ⟨hf,?_,fun I ↦ ?_⟩
  · apply smul_right_injective _ hd.ne'
    change (d • Y).submatrix r id = d • (1 : Mat ℤ n n)
    rw [← he,Affine.numerator]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,Matrix.mul_smul,
      mul_adjugate,smul_smul,Int.sign_mul_self,Int.natCast_natAbs,hb]
  conv_lhs => rw [← hf,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,
    det_mul,abs_mul,hb]

private theorem testingRankOrderPromises_aux_uniform_iff (hd : 0 < d) (hb : |(A.submatrix r id).det| = d) :
    let Y := Affine.numerator A r
    let T := Y.map Int.sign
    testingRankOrderPromises_aux_Uniform A d ↔ Y = d • T ∧ TotallyUnimodular T := by
  intro Y T
  constructor
  · intro h
    have he : Y = d • T := by
      ext i j
      change Y i j = d * (Y i j).sign
      by_cases hz : Y i j = 0
      · simp [hz]
      have hx := testingRankOrderPromises_aux_exchange (abs_ne_zero.mp (hb.symm ▸ hd.ne')) i j
      have hw := h (Function.update r j i) (abs_ne_zero.mp (hx.symm ▸ abs_ne_zero.mpr hz))
      have := hx.symm.trans hw
      change |Y i j| = d at this
      rw [Affine.int_sign]
      split_ifs <;> simp only [← Int.natCast_natAbs] at this <;> omega
    obtain ⟨_,hi,hp⟩ := testingRankOrderPromises_aux_product hd hb he
    refine ⟨he,(isTotallyUnimodular_iff _).mpr fun k I J ↦
      (Affine.sign_iff_abs_le _).mpr ?_⟩
    by_cases hj : Function.Injective J
    · obtain ⟨K,hK⟩ := Affine.complete_minor hi I J hj
      rw [← hK]
      by_cases hz : (A.submatrix K id).det = 0
      · have h' := hp K
        rw [hz,abs_zero] at h'
        rw [(mul_eq_zero.mp h'.symm).resolve_right hd.ne']
        decide
      exact (mul_right_cancel₀ hd.ne' ((hp K).symm.trans ((h K hz).trans (one_mul d).symm))).le
    obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hj
    rw [det_zero_of_column_eq hne (fun _ ↦ by simp [hxy])]
    norm_num
  rintro ⟨he,ht⟩ I hi
  rw [(testingRankOrderPromises_aux_product hd hb he).2.2]
  have hn : (T.submatrix I id).det ≠ 0 := by
    intro hz
    have h := (testingRankOrderPromises_aux_product hd hb he).2.2 I
    simp [hz,hi] at h
  rw [le_antisymm (Affine.tu_minor ht I id) (Int.add_one_le_of_lt (abs_pos.mpr hn)),one_mul]

private theorem testingRankOrderPromises_aux_unit_iff (hb : |(A.submatrix r id).det| = 1) :
    testingRankOrderPromises_aux_Unknown (Affine.numerator A r) ↔ testingRankOrderPromises_aux_Full A := by
  have hd := testingRankOrderPromises_aux_product zero_lt_one hb (one_smul ℤ (Affine.numerator A r)).symm
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨fun m hm ↦ hb ▸ (dvd_abs _ _).mpr (hm r),a,ha,fun I ↦ ?_⟩
    exact (h n I id).congr_abs (by rw [hd.2.2,mul_one])
  rintro ⟨_,a,ha,h⟩
  refine ⟨a,ha,fun k I J ↦ ?_⟩
  obtain ⟨x,hx,hx'⟩ := Affine.numerator_scaled (by decide : (1:ℤ) ≠ 0) hb h k I J
  rw [one_mul,one_pow,one_mul] at hx'
  rw [hx']
  exact hx

end

private theorem testingRankOrderPromises_aux_basis {p n : ℕ} {A : Mat ℤ p n} (h : (overQ A).rank = n) :
    (A.submatrix (Greedy.order (overQ A) ∅ h) id).det ≠ 0 := by
  let I := Greedy.order (overQ A) ∅ h
  have hl : LinearIndependent ℚ (overQ (A.submatrix I id)).row := (Greedy.order_spec _ ∅ h).2
  have hd := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl))
  rw [← Lattice.Inverse.detCast] at hd
  exact Int.cast_ne_zero.mp hd

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {r : ∀ u, Fin (n u) → Fin (p u)}

private theorem testingRankOrderPromises_aux_uniform (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun i ↦ (r u i).val))
    (hne : ∀ u, ((A u).submatrix (r u) id).det ≠ 0) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Uniform (A u) |((A u).submatrix (r u) id).det|) := by
  obtain ⟨hd,hy⟩ := testingRankOrderPromises_aux_numerator hA hr hne
  have ht := testingRankOrderPromises_aux_map (f := fun _ ↦ Int.sign) hy fun _ _ _ _ _ h ↦ testingRankOrderPromises_aux_sign h
  have hx := testingRankOrderPromises_aux_sum ht ht hd (Run.literalInt E 0)
  simp only [zero_smul,add_zero] at hx
  exact ((testingRankOrderPromises_aux_check hs (testingRankOrderPromises_aux_matrixEq hy hx)).conj (testingRankOrderPromises_aux_tu hs ht hr.len)).iff
    fun u ↦ (testingRankOrderPromises_aux_uniform_iff (abs_pos.mpr (hne u)) rfl).symm

private theorem testingRankOrderPromises_aux_unitFull (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    testingRankOrderPromises_aux_Check E (fun u ↦ (overQ (A u)).rank = n u ∧ testingRankOrderPromises_aux_Uniform (A u) 1) := by
  refine (testingRankOrderPromises_aux_check hs (hA.matrixRank.eq hn)).branch ?_ ?_
  · intro D l
    have hi := (hA.pull l).greedyOrder (hA.len.empty.pull l) (fun u ↦ u.2)
    have hd := (testingRankOrderPromises_aux_numerator (hA.pull l) hi fun u ↦ testingRankOrderPromises_aux_basis u.2).1
    have hh := testingRankOrderPromises_aux_uniform (l.silent hs) (hA.pull l) hi fun u ↦ testingRankOrderPromises_aux_basis u.2
    refine ((testingRankOrderPromises_aux_check (l.silent hs) (hd.eqZ (Run.literalInt D 1))).conj hh).iff fun u ↦ ?_
    constructor
    · rintro ⟨e,h⟩
      exact ⟨u.2,e ▸ h⟩
    intro h
    have e := h.2 _ (testingRankOrderPromises_aux_basis u.2)
    exact ⟨e,e.symm ▸ h.2⟩
  intro D l
  exact testingRankOrderPromises_aux_constant D false fun u ↦ by simp [u.2]

private theorem testingRankOrderPromises_aux_unitBasis (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun i ↦ (r u i).val))
    (hb : ∀ u, |((A u).submatrix (r u) id).det| = 1) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Full (A u)) := by
  have hy := (testingRankOrderPromises_aux_numerator hA hr fun u ↦ abs_ne_zero.mp ((hb u).symm ▸ one_ne_zero)).2
  exact (testingRankOrderPromises_aux_unit hs hy hr.len).iff fun u ↦ testingRankOrderPromises_aux_unit_iff (hb u)

end

/-! ### The second unit bound in the nonunit case -/

section

variable {p n : ℕ} {A T : Mat ℤ p n} {r : Fin n → Fin p} {d a ν : ℤ}
    {u : Vec ℤ p} {v : Vec ℤ n} {i : Fin p} {j : Fin n}

private def testingRankOrderPromises_aux_W (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (j : Fin n) (ν : ℤ) :=
  T - vecMulVec (u + ν • T.col j) v

/-- Add ν times the pivot column to the border. The new corner is one, so
eliminating it realizes the bordered determinant as an ordinary minor. -/
private theorem testingRankOrderPromises_aux_border (hv : v j = 1) (I : Fin n → Fin p) :
    ((testingRankOrderPromises_aux_W T u v j ν).submatrix I id).det =
      (1-ν)*(T.submatrix I id).det -
        Affine.slope (T.submatrix I id) (vecMulVec (u ∘ I) v) := by
  let B := T.submatrix I id
  let z := u ∘ I
  let M := Affine.frame B z v (1-ν)
  let f : Fin 1 ⊕ Fin n := .inl 0
  let t : Fin 1 ⊕ Fin n := .inr j
  have he : Affine.frame B (z + ν • B.col j) v 1 =
      M.updateCol f (fun k ↦ M k f + ν • M k t) := by
    ext (x|x) (y|y)
    all_goals try rw [Subsingleton.elim y 0]
    all_goals simp [f,t,M,Affine.frame,fromBlocks,hv]
  change (B - vecMulVec (z + ν • B.col j) v).det = _
  rw [← Affine.det_frame_one,he,det_updateCol_add_smul_self M
    (show f ≠ t by simp [f,t])]
  exact Affine.det_frame _ _ _ _

private theorem testingRankOrderPromises_aux_identity (hr : Affine.Ratio a ν d)
    (hb : |(A.submatrix r id).det| = d)
    (he : Affine.numerator A r = d • T + (a+1) • vecMulVec u v)
    (hv : v j = 1) (I : Fin n → Fin p) :
    |(A.submatrix I id).det| =
      |GroupOptimization.Affine.atParam a ((testingRankOrderPromises_aux_W T u v j ν).submatrix I id).det
        (T.submatrix I id).det| := by
  have hx := congrArg (fun M : Mat ℤ p n ↦ (M.submatrix I id).det) (testingRankOrderPromises_aux_den hb)
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul] at hx
  change _ = (d • A.submatrix I id).det at hx
  rw [det_smul,Fintype.card_fin] at hx
  have hz : d * ((Affine.numerator A r).submatrix I id).det =
      d^n * (d * (T.submatrix I id).det +
        (a+1) * Affine.slope (T.submatrix I id) (vecMulVec (u ∘ I) v)) := by
    rw [he]
    exact Affine.det_pencil (T.submatrix I id) (GroupOptimization.Affine.Cross.outer (u ∘ I) v) _ _
  have hh := congrArg abs hx
  rw [abs_mul,hb,mul_comm,← abs_of_pos (show 0 < d by linarith [hr.min]),
    ← abs_mul,hz,abs_mul,abs_mul,abs_of_pos (show 0 < d by linarith [hr.min])] at hh
  have hdet := mul_left_cancel₀ (abs_ne_zero.mpr (pow_ne_zero n hr.ne)) hh
  rw [← hdet,testingRankOrderPromises_aux_border hv,
    GroupOptimization.Affine.atParam]
  apply abs_eq_abs.mpr
  right
  rw [hr.eq]
  ring

private theorem testingRankOrderPromises_aux_pairs {x : ℤ} (ha : 3 ≤ a) (hx : Affine.Allowed a x)
    (hn : |x| ≠ 1) :
    let t := Affine.whole a x
    let b := Affine.extra a ν x
    (t = 0 ∧ b = 0) ∨ ∃ l, ∃ s : ℤ, |s| = 1 ∧
      t = s * (magnitudePairs ν l).1 ∧ b = s * (magnitudePairs ν l).2 := by
  dsimp only [Affine.whole,Affine.extra]
  by_cases hz : x = 0
  · left; simp [hz,Affine.leftOf,Affine.rightOf]
  have hs : |x.sign| = 1 := by
    rw [← Int.natCast_natAbs,Int.natAbs_sign]; simp [hz]
  have h : |x| = a ∨ |x| = a+1 ∨ |x| = 2*a+1 := by
    simp only [Affine.Allowed,← Int.natCast_natAbs] at hx hn ⊢
    omega
  right
  rcases h with h|h|h
  · refine ⟨1,x.sign,hs,?_⟩
    simp [Affine.leftOf,Affine.rightOf,h,magnitudePairs,show a ≠ 1 by omega]
    ring
  · refine ⟨2,x.sign,hs,?_⟩
    simp [Affine.leftOf,Affine.rightOf,h,magnitudePairs,show a ≠ 0 by omega]
  · refine ⟨3,x.sign,hs,?_⟩
    simp [Affine.leftOf,Affine.rightOf,h,magnitudePairs,show 2*a+1 ≠ a by omega,
      show 2*a+1 ≠ 1 by omega,show 2*a+1 ≠ a+1 by omega]
    ring

/-- Claim I.B is used only to prove necessity. Its algorithm has a promise,
so the test on arbitrary inputs decodes the entries itself. Uniqueness modulo
a+1 identifies the TU part of the claim with that decoding. -/
private theorem testingRankOrderPromises_aux_decode (h : ChosenBasis A r a ν) (hr : Affine.Ratio a ν d)
    (hb : |(A.submatrix r id).det| = d)
    (hp : (Affine.numerator A r) i j ≠ 0) (hd : |Affine.numerator A r i j| ≠ d) :
    let Y := Affine.numerator A r
    let T := Y.map (Affine.whole a)
    let U := Y.map (Affine.extra a ν)
    TotallyUnimodular T ∧ U = vecMulVec (U.col j) (Affine.signedRow U i j) ∧
      Affine.signedRow U i j j = 1 := by
  intro Y T U
  obtain ⟨_,_,_,run⟩ := rankOneFractionalPart
  obtain ⟨_,_,_,_,_,_,S,b,c,_,hf,_⟩ := run p n A r a ν h
  obtain ⟨ht,_,_,_,_,hm,_⟩ := hf
  have he : Y = d • S + (a+1) • vecMulVec b c := by
    have hw : overQ Y = (d : ℚ) • MinorBasis.M A r := Affine.numerator_cast hr.ne hb
    rw [hm,show MinorBasis.d a ν = d from hr.eq.symm] at hw
    have hn : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr.ne
    ext x y
    have hx := congrFun (congrFun hw x) y
    apply (Int.cast_inj (α := ℚ)).mp
    simp only [MinorBasis.ζ,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,overQ,
      Matrix.map_apply,Int.coe_castRingHom,Int.cast_add,Int.cast_mul] at hx ⊢
    rw [hx]
    field_simp
  obtain ⟨_,hy,hn,_⟩ := h.scaled
  rw [show MinorBasis.d a ν = d from hr.eq.symm] at hy
  obtain ⟨he',ht',hu⟩ := hy.decompose hr hn
  have eq : T = S := by
    ext x y
    have hh : d * T x y + (a+1) * U x y = d * S x y + (a+1) * (vecMulVec b c) x y :=
      congrFun (congrFun (he'.symm.trans he) x) y
    apply Affine.small_equal (m := a+1)
    · refine ⟨ν * (T x y - S x y) + U x y - vecMulVec b c x y,?_⟩
      rw [hr.eq] at hh
      linear_combination -hh
    have hs := GroupOptimization.Affine.tu_ternary ht x y
    have ht₁ : |T x y| ≤ 1 := ht' x y
    linarith [hr.large]
  have eq' : U = vecMulVec b c := by
    apply smul_right_injective _ (by linarith [hr.large] : a+1 ≠ 0)
    exact add_left_cancel (show d • T + (a+1) • U = d • T + (a+1) • vecMulVec b c from
      he'.symm.trans (by rw [eq]; exact he))
  have hc : Affine.Cross U := by
    rw [eq']
    intro x y k l
    simp only [vecMulVec_apply]
    ring
  have nz : U i j ≠ 0 := by
    intro hz
    have hw : Affine.numerator A r i j = d * T i j + (a+1)*U i j :=
      congrFun (congrFun he' i) j
    rw [hz,mul_zero,add_zero] at hw
    have h1 : T i j ≠ 0 := right_ne_zero_of_mul (hw ▸ hp)
    apply hd
    rw [hw,abs_mul,abs_of_pos (show 0 < d by linarith [hr.min]),
      le_antisymm (show |T i j| ≤ 1 from ht' i j) (Int.add_one_le_of_lt (abs_pos.mpr h1)),mul_one]
  have hx := hc.pivot hu nz
  exact ⟨eq.symm ▸ ht,hx.2.2.2,hx.2.1⟩

end

section

variable {p n : ℕ} {A : Mat ℤ p n} {r : Fin n → Fin p} {a ν d : ℤ}
  {i : Fin p} {j : Fin n}

private def testingRankOrderPromises_aux_Pass (Y : Mat ℤ p n) (d a ν : ℤ) (i : Fin p) (j : Fin n) :=
  let T := Y.map (Affine.whole a)
  let U := Y.map (Affine.extra a ν)
  let u := U.col j
  let v := Affine.signedRow U i j
  let W := testingRankOrderPromises_aux_W T u v j ν
  Affine.Ratio a ν d ∧ v j = 1 ∧ U = vecMulVec u v ∧ Affine.Ternary U ∧
    Y = d • T + (a+1) • vecMulVec u v ∧
    TotallyUnimodular T ∧ (overQ W).rank = n ∧ testingRankOrderPromises_aux_Uniform W 1

private theorem testingRankOrderPromises_aux_passes (hb : |(A.submatrix r id).det| = d)
    (hp : Affine.numerator A r i j ≠ 0) (hd : |Affine.numerator A r i j| ≠ d)
    (hr : Affine.Ratio a ν d) (h : ChosenBasis A r a ν) :
    testingRankOrderPromises_aux_Pass (Affine.numerator A r) d a ν i j := by
  let Y := Affine.numerator A r
  let T := Y.map (Affine.whole a)
  let U := Y.map (Affine.extra a ν)
  let u := U.col j
  let v := Affine.signedRow U i j
  let W := testingRankOrderPromises_aux_W T u v j ν
  obtain ⟨ht,hu,hv⟩ := testingRankOrderPromises_aux_decode h hr hb hp hd
  obtain ⟨_,hy,hn,_⟩ := h.scaled
  rw [show MinorBasis.d a ν = d from hr.eq.symm] at hy
  have he : Y = d • T + (a+1) • vecMulVec u v := (hy.decompose hr hn).1.trans
    (congrArg (fun V ↦ d • T + (a+1) • V) hu)
  have bounds := twoUnitBounds A r a ν h T (vecMulVec u v) (by
    intro x y
    rw [← hr.eq]
    constructor
    · have eq : (Y x y : ℚ) = (d : ℚ) * Affine.normalized A r x y :=
        congrFun (congrFun (Affine.numerator_cast hr.ne hb) x) y
      exact eq.symm.trans (congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun he x) y))
    rw [← show U = vecMulVec u v from hu]
    exact testingRankOrderPromises_aux_pairs hr.large (hy.entry hr.ne x y) (hn x y))
  have hw (I : Fin n → Fin p) : |(W.submatrix I id).det| ≤ 1 := by
    have ht' := bounds n I id (T.submatrix I id).det
      (Affine.slope (T.submatrix I id) (vecMulVec (u ∘ I) v))
      (fun t ↦ Affine.det_outer _ _ _ t)
    change |((testingRankOrderPromises_aux_W T u v j ν).submatrix I id).det| ≤ 1
    rw [testingRankOrderPromises_aux_border (v := v) hv]
    convert ht'.2 using 1
    apply abs_eq_abs.mpr
    right
    ring
  refine ⟨hr,hv,hu,(hy.decompose hr hn).2.2,he,ht,?_,fun I hi ↦ le_antisymm (hw I) (Int.add_one_le_of_lt (abs_pos.mpr hi))⟩
  -- Otherwise the identity would make every nonzero magnitude equal to a.
  by_contra hne
  have hz (I : Fin n → Fin p) (hI : (A.submatrix I id).det ≠ 0) :
      |(A.submatrix I id).det| = |a| := by
    have hw' : (W.submatrix I id).det = 0 := by_contra fun e ↦ hne (testingRankOrderPromises_aux_rank e)
    have hh := testingRankOrderPromises_aux_identity hr hb he (j := j) hv I
    change |(A.submatrix I id).det| =
      |GroupOptimization.Affine.atParam a (W.submatrix I id).det (T.submatrix I id).det| at hh
    rw [hw',GroupOptimization.Affine.atParam,mul_zero,zero_sub,abs_neg,abs_mul] at hh
    have hn' : (T.submatrix I id).det ≠ 0 := by
      intro e
      simp [e,hI] at hh
    rw [hh,le_antisymm (Affine.tu_minor ht I id) (Int.add_one_le_of_lt (abs_pos.mpr hn')),mul_one]
  have h₀ := abs_ne_zero.mp (hb.symm ▸ hr.ne)
  have h₁ := testingRankOrderPromises_aux_exchange h₀ i j
  exact hd (h₁.symm.trans ((hz _ (abs_ne_zero.mp (h₁.symm ▸ abs_ne_zero.mpr hp))).trans
    ((hz _ h₀).symm.trans hb)))

private theorem testingRankOrderPromises_aux_accept (hb : |(A.submatrix r id).det| = d)
    (hp : Affine.numerator A r i j ≠ 0) (hd : |Affine.numerator A r i j| ≠ d)
    (h : testingRankOrderPromises_aux_Pass (Affine.numerator A r) d a ν i j) : testingRankOrderPromises_aux_Full A := by
  obtain ⟨hr,hv,_,_,he,ht,_,hw⟩ := h
  have hf (I : Fin n → Fin p) : Allowed a (A.submatrix I id).det := by
    refine (GroupOptimization.Affine.allowed_atParam a ?_ (Affine.tu_minor ht I id)).congr_abs
      (testingRankOrderPromises_aux_identity hr hb he hv I).symm
    exact (show ∀ z : ℤ, (z ≠ 0 → |z| = 1) → |z| ≤ 1 from
      fun z hz ↦ by by_cases h' : z = 0; simp [h']; exact (hz h').le) _ (hw I)
  refine ⟨fun m hm ↦ ?_,a,hr.large,hf⟩
  have h₀ := abs_ne_zero.mp (hb.symm ▸ hr.ne)
  have h₁ := testingRankOrderPromises_aux_exchange h₀ i j
  obtain ⟨c,b,hh⟩ := testingRankOrderPromises_aux_coprime (hf _) (hf r) (abs_ne_zero.mp (h₁.symm ▸ abs_ne_zero.mpr hp))
    h₀ (by rw [h₁,hb]; exact hd)
  rw [← hh]
  exact dvd_add (dvd_mul_of_dvd_right (hm _) _) (dvd_mul_of_dvd_right (hm _) _)

end

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {r : ∀ u, Fin (n u) → Fin (p u)} {i : ∀ u, Fin (p u)} {j : ∀ u, Fin (n u)}
  {a ν d : Ω → ℤ}

private theorem testingRankOrderPromises_aux_outer {b : ∀ u, Vec ℤ (p u)} {c : ∀ u, Vec ℤ (n u)}
    (hb : SP E (fun u ↦ .heights (b u))) (hc : SP E (fun u ↦ .heights (c u))) :
    SP E (fun u ↦ .mat (overQ (vecMulVec (b u) (c u)))) := by
  refine hb.len.vec fun _ l hi ↦ ?_
  exact ((hb.pull l).entry hi).timesHeights (hc.pull l)

private theorem testingRankOrderPromises_aux_passCode (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u)))
    (hd : SP E (fun u ↦ .rat (d u))) (ha : SP E (fun u ↦ .rat (a u)))
    (hv : SP E (fun u ↦ .rat (ν u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Pass (A u) (d u) (a u) (ν u) (i u) (j u)) := by
  have hz : SP E (fun u ↦ .rat (a u+1 : ℤ)) :=
    (ha.addQ (Run.oneQ E)).congr fun _ ↦ by simp
  have he : SP E (fun u ↦ .rat (ν u * (a u+1) - 1 : ℤ)) :=
    ((hv.mulQ hz).subQ (Run.oneQ E)).congr fun _ ↦ by simp
  have hg := ((Run.literalInt E 3).leQ ha).iff (B := fun u ↦ 3 ≤ a u) fun _ ↦ Int.cast_le
  have hf := (hv.eqZ (Run.literalInt E 1)).disj (hv.eqZ (Run.literalInt E 2))
  have hr := (hg.conj (hf.conj (hd.eqZ he))).iff (B := fun u ↦ Affine.Ratio (a u) (ν u) (d u))
    fun _ ↦ ⟨fun ⟨x,y,z⟩ ↦ ⟨x,y,z⟩,fun h ↦ ⟨h.large,h.branch,h.eq⟩⟩
  have ht := testingRankOrderPromises_aux_map (f := fun u ↦ Affine.whole (a u)) hA (by
    intro V D π t l hx
    exact (testingRankOrderPromises_aux_right (ha.pull l) hx).negQ.congr fun _ ↦ by simp [Affine.whole,Affine.rightOf,rightOf])
  have hu := testingRankOrderPromises_aux_map (f := fun u ↦ Affine.extra (a u) (ν u)) hA (by
    intro V D π t l hx
    have h := testingRankOrderPromises_aux_right (ha.pull l) hx
    exact ((testingRankOrderPromises_aux_left (ha.pull l) hx).addQ (((hv.pull l).subQ (Run.oneQ D)).mulQ h)).congr
      fun _ ↦ by simp [Affine.extra,Affine.leftOf,Affine.rightOf,leftOf,rightOf])
  let U := fun u ↦ (A u).map (Affine.extra (a u) (ν u))
  have hb : SP E (fun u ↦ .heights ((U u).col (j u))) := hu.matrixColumn hj
  have hc : SP E (fun u ↦ .heights (Affine.signedRow (U u) (i u) (j u))) :=
    ((hu.line hi).entry hj).timesHeights (hu.line hi)
  have h1 := (hc.entry hj).eqZ (Run.literalInt E 1)
  have outer := testingRankOrderPromises_aux_outer hb hc
  have h2 := testingRankOrderPromises_aux_matrixEq hu outer
  have h3 : SP E (fun u ↦ .bit (decide (Affine.Ternary (U u)))) := by
    refine (hu.len.all (R := fun u x ↦ ∀ y, |U u x y| ≤ 1) ?_).iff fun _ ↦ Iff.rfl
    intro D l hx
    have row := (hu.pull l).line hx
    refine (row.len.all (R := fun u y ↦ |U u.1 u.2 y| ≤ 1) ?_).congr fun _ ↦ by congr 2
    intro F b hy
    refine (((row.pull b).entry hy).absQ.leQ (Run.oneQ F)).iff fun _ ↦ ?_
    simp only [U,overQ,Matrix.map_apply,Int.coe_castRingHom,← Int.cast_abs]
    norm_cast
  have hm := testingRankOrderPromises_aux_matrixEq hA (testingRankOrderPromises_aux_sum ht outer hd hz)
  have hs' := hb.addHeights (hv.timesHeights (ht.matrixColumn hj))
  have hw := testingRankOrderPromises_aux_unitFull hs (testingRankOrderPromises_aux_sub ht (testingRankOrderPromises_aux_outer hs' hc)) hn
  have data := (testingRankOrderPromises_aux_check hs hm).conj ((testingRankOrderPromises_aux_tu hs ht hn).conj hw)
  exact (testingRankOrderPromises_aux_check hs hr).conj ((testingRankOrderPromises_aux_check hs h1).conj
    ((testingRankOrderPromises_aux_check hs h2).conj ((testingRankOrderPromises_aux_check hs h3).conj data)))

private theorem testingRankOrderPromises_aux_update (hr : SP E (fun u ↦ .indices fun t ↦ (r u t).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .indices fun t ↦ (Function.update (r u) (j u) (i u) t).val) := by
  refine hr.len.vec fun _ l ht ↦ ?_
  refine ((ht.eqFin (hj.pull l)).ite (hi.pull l) ((hr.pull l).indexAt ht)).congr fun u ↦ ?_
  by_cases he : u.2 = j u.1 <;> simp [he]

private theorem testingRankOrderPromises_aux_scan {P : Ω → Prop} {R : Ω → ℤ → Prop} [∀ u, DecidablePred (R u)]
    (hs : ∀ u, E.oracle u = silent) (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hn : SP E (fun u ↦ .idx (n u)))
    (test : ∀ ⦃V : Type⦄ ⦃D : Env V⦄ ⦃π : V → Ω⦄ ⦃x : V → ℤ⦄,
      Lift D E π → SP D (fun u ↦ .rat (x u)) →
        SP D (fun u ↦ .bit (decide (R (π u) (x u)))))
    (yes : ∀ D : Env {u // ∃ i j, R u (A u i j)}, Lift D E Subtype.val →
      ∀ (i : ∀ u : {u // ∃ i j, R u (A u i j)}, Fin (p u.1))
        (j : ∀ u : {u // ∃ i j, R u (A u i j)}, Fin (n u.1)),
        SP D (fun u ↦ .idx (i u).val) → SP D (fun u ↦ .idx (j u).val) →
        (∀ u : {u // ∃ i j, R u (A u i j)}, R u.1 (A u.1 (i u) (j u))) → testingRankOrderPromises_aux_Check D (fun u ↦ P u.1))
    (no : ∀ D : Env {u // ¬ ∃ i j, R u (A u i j)}, Lift D E Subtype.val →
      testingRankOrderPromises_aux_Check D (fun u ↦ P u.1)) :
    testingRankOrderPromises_aux_Check E P := by
  have hx := testingRankOrderPromises_aux_search (R := fun u i j ↦ R u (A u i j)) ha.len hn
    (fun _ _ _ l _ _ hi hj ↦ (test l (((ha.pull l).line hi).entry hj)).congr fun _ ↦ by congr 2)
  refine (testingRankOrderPromises_aux_check hs hx.1).branch ?_ no
  intro D l
  obtain ⟨i,j,hi,hj,h⟩ := (testingRankOrderPromises_aux_search (R := fun (u : {u // ∃ i j, R u (A u i j)}) i j ↦ R u.1 (A u.1 i j))
    (ha.len.pull l) (hn.pull l) (fun _ _ _ b _ _ hi hj ↦ (test (b.trans l)
      (((ha.pull (b.trans l)).line hi).entry hj)).congr fun _ ↦ by congr 2)).2 fun u ↦ u.2
  exact yes D l i j hi hj h

end

/-! ### Selecting the basis without an input promise -/

section

variable {p n : ℕ} {A : Mat ℤ p n} {r : Fin n → Fin p} {i : Fin p} {j : Fin n}
  {a d w : ℤ}

private def testingRankOrderPromises_aux_guess (d w : ℤ) :=
  if max d w = 2 * min d w - 1 then min d w - 1 else min d w

private def testingRankOrderPromises_aux_Selected (A : Mat ℤ p n) (r : Fin n → Fin p) (a : ℤ) :=
  3 ≤ a ∧ (∀ I : Fin n → Fin p, Allowed a (A.submatrix I id).det) ∧ PreferredBasis A r a

private theorem testingRankOrderPromises_aux_select (hb : |(A.submatrix r id).det| = d)
    (he : |(A.submatrix (Function.update r j i) id).det| = w)
    (hd : 1 < d) (hw : 1 < w) (hne : w ≠ d) (h : testingRankOrderPromises_aux_Full A) :
    let a := testingRankOrderPromises_aux_guess d w
    ((w = a ∨ d = a+1) → testingRankOrderPromises_aux_Selected A (Function.update r j i) a) ∧
    (¬ (w = a ∨ d = a+1) → testingRankOrderPromises_aux_Selected A r a) := by
  obtain ⟨b,hb',hm⟩ := h.2
  have hh {x z : ℤ} (h : Allowed b x) (he : |x| = z) (hz : 1 < z) :
      z = b ∨ z = b+1 ∨ z = 2*b+1 := by
    simp only [Allowed,← Int.natCast_natAbs] at h he
    omega
  have hx := hh (hm _) hb hd
  have hy := hh (hm _) he hw
  have hg : testingRankOrderPromises_aux_guess d w = b := by unfold testingRankOrderPromises_aux_guess; split <;> omega
  dsimp only
  rw [hg]
  constructor
  · intro h'
    refine ⟨hb',hm,j,r j,?_⟩
    dsimp only
    rw [Function.update_idem,Function.update_eq_self,hb,he]
    omega
  intro h'
  refine ⟨hb',hm,j,i,?_⟩
  dsimp only
  rw [hb,he]
  omega

private theorem testingRankOrderPromises_aux_chosen (h : testingRankOrderPromises_aux_Full A) (hs : testingRankOrderPromises_aux_Selected A r a)
    (hb : |(A.submatrix r id).det| = d) (hd : 0 < d)
    (hn : ∀ i j, |Affine.numerator A r i j| ≠ 1) :
    let ν := if d = a then (1 : ℤ) else 2
    Affine.Ratio a ν d ∧ ChosenBasis A r a ν := by
  intro ν
  obtain ⟨ha,hm,hp⟩ := hs
  have hν : ν = 1 ∨ ν = 2 := by unfold ν; split <;> simp
  have he : d = ν*(a+1)-1 := by
    obtain ⟨i,j,hij⟩ := hp
    dsimp only at hij
    rw [hb] at hij
    unfold ν; split <;> omega
  have hz : MinorBasis.d a ν = d := he.symm
  have hr := testingRankOrderPromises_aux_rank (abs_ne_zero.mp (hb.symm ▸ hd.ne'))
  refine ⟨⟨ha,hν,he⟩,ha,hν,(testingRankOrderPromises_aux_primitive hr).mpr (fun m hg ↦
    h.1 m fun I ↦ hg I id),hm,hp,hb.trans hz.symm,?_⟩
  intro i j
  have ht : (Affine.numerator A r i j : ℚ) = (d : ℚ) * MinorBasis.M A r i j :=
    congrFun (congrFun (Affine.numerator_cast hd.ne' hb) i) j
  rw [hz,← ht,← Int.cast_abs]
  exact_mod_cast hn i j

private theorem testingRankOrderPromises_aux_noAlt (hb : |(A.submatrix r id).det| = d) (hd : 1 < d)
    (hn : ¬ ∃ i j, Affine.numerator A r i j ≠ 0 ∧ |Affine.numerator A r i j| ≠ d) :
    ¬ testingRankOrderPromises_aux_Full A := by
  intro h
  let Y := Affine.numerator A r
  have he : Y = d • Y.map Int.sign := by
    ext i j
    change Y i j = d * (Y i j).sign
    by_cases hz : Y i j = 0
    · simp [hz]
    have hx : |Y i j| = d := by_contra fun e ↦ hn ⟨i,j,hz,e⟩
    rw [Affine.int_sign]
    split_ifs <;> simp only [← Int.natCast_natAbs] at hx <;> omega
  have hx := (testingRankOrderPromises_aux_product (by omega : 0 < d) hb he).1
  have hw := h.1 (A.submatrix r id).det fun I ↦ by
    conv_rhs => rw [← hx,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul]
    exact dvd_mul_left _ _
  have := Int.natAbs_le_of_dvd_ne_zero hw one_ne_zero
  rw [← Int.natCast_natAbs] at hb
  omega

end

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {r : ∀ u, Fin (n u) → Fin (p u)} {i : ∀ u, Fin (p u)} {j : ∀ u, Fin (n u)}
  {a : Ω → ℤ}

private theorem testingRankOrderPromises_aux_selected (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun k ↦ (r u k).val))
    (ha : SP E (fun u ↦ .rat (a u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val))
    (hb : ∀ u, ((A u).submatrix (r u) id).det ≠ 0)
    (he : ∀ u, ((A u).submatrix (Function.update (r u) (j u) (i u)) id).det ≠ 0)
    (hne : ∀ u, |((A u).submatrix (Function.update (r u) (j u) (i u)) id).det| ≠
      |((A u).submatrix (r u) id).det|)
    (h : ∀ u, testingRankOrderPromises_aux_Full (A u) → testingRankOrderPromises_aux_Selected (A u) (r u) (a u)) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Full (A u)) := by
  obtain ⟨hd,hy⟩ := testingRankOrderPromises_aux_numerator hA hr hb
  refine testingRankOrderPromises_aux_scan (R := fun _ x ↦ |x| = 1) hs hy hr.len ?_ ?_ ?_
  · intro V D π x l hx
    exact (hx.absQ.eqQ (Run.oneQ D)).iff fun _ ↦ by rw [← Int.cast_abs]; norm_cast
  · intro D l x y hx hy hu
    exact testingRankOrderPromises_aux_unitBasis (l.silent hs) (hA.pull l) (testingRankOrderPromises_aux_update (hr.pull l) hy hx)
      fun u ↦ (testingRankOrderPromises_aux_exchange (hb _) _ _).trans (hu u)
  intro D l
  have hv : SP E (fun u ↦ .rat ((if |((A u).submatrix (r u) id).det| = a u then 1 else 2) : ℤ)) :=
    ((hd.eqZ ha).iteQ (Run.literalInt E 1) (Run.literalInt E 2)).congr fun _ ↦ by simp
  refine (testingRankOrderPromises_aux_passCode (l.silent hs) (hy.pull l) (hr.len.pull l) (hd.pull l) (ha.pull l)
    (hv.pull l) (hi.pull l) (hj.pull l)).iff fun u ↦ ?_
  have hh := testingRankOrderPromises_aux_exchange (hb u.1) (i u.1) (j u.1)
  have hp := abs_ne_zero.mp (hh ▸ abs_ne_zero.mpr (he u.1))
  have ht := hh.symm.trans_ne (hne u.1)
  refine ⟨testingRankOrderPromises_aux_accept rfl hp ht,fun hf ↦ ?_⟩
  have hv' := testingRankOrderPromises_aux_chosen hf (h _ hf) rfl (abs_pos.mpr (hb _))
    (fun x y e ↦ u.2 ⟨x,y,e⟩)
  exact testingRankOrderPromises_aux_passes rfl hp ht hv'.1 hv'.2

private theorem testingRankOrderPromises_aux_orient (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun k ↦ (r u k).val))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val))
    (hb : ∀ u, 1 < |((A u).submatrix (r u) id).det|)
    (hw : ∀ u, 1 < |Affine.numerator (A u) (r u) (i u) (j u)|)
    (hne : ∀ u, |Affine.numerator (A u) (r u) (i u) (j u)| ≠
      |((A u).submatrix (r u) id).det|) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Full (A u)) := by
  have h₀ (u) := abs_pos.mp (zero_lt_one.trans (hb u))
  have hh (u) := testingRankOrderPromises_aux_exchange (h₀ u) (i u) (j u)
  have h₁ (u) := abs_pos.mp ((hh u).symm ▸ zero_lt_one.trans (hw u))
  obtain ⟨hd,hy⟩ := testingRankOrderPromises_aux_numerator hA hr h₀
  have hz : SP E (fun u ↦ .rat (|Affine.numerator (A u) (r u) (i u) (j u)| : ℤ)) :=
    ((hy.line hi).entry hj).absQ.congr fun _ ↦ by simp [overQ]
  -- Distinct nonzero magnitudes must be coprime. In particular an integral
  -- entry here rules out the promise before any exchange is attempted.
  have guard : testingRankOrderPromises_aux_Check E (fun u ↦ ¬ |((A u).submatrix (r u) id).det| ∣
      |Affine.numerator (A u) (r u) (i u) (j u)|) := by
    apply Seed.Integral.simulated
    refine (ISP.dividesZ hs hd hz).share hs fun _ l hx ↦ ?_
    exact (hx.neg.integer (l.silent hs)).congr fun _ ↦ by congr 2
  suffices h : testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Full (A u)) by
    refine (guard.conj h).iff fun u ↦ ⟨And.right,fun hf ↦ ⟨?_,hf⟩⟩
    intro he
    obtain ⟨_,_,hm⟩ := hf.2
    have hc := testingRankOrderPromises_aux_coprime (hm _) (hm _) (h₀ u) (h₁ u) ((hh u).trans_ne (hne u)).symm
    rw [← hh u,abs_dvd,dvd_abs] at he
    have hx := Int.isUnit_iff.mp (hc.isUnit_of_dvd he)
    have ht := hb u
    rcases hx with hx|hx <;> norm_num [hx] at ht
  have ht := hd.minQ hz
  have hc := (hd.maxQ hz).eqQ (((Run.literalInt E 2).mulQ ht).subQ (Run.oneQ E))
  have ha : SP E (fun u ↦ .rat (testingRankOrderPromises_aux_guess |((A u).submatrix (r u) id).det|
      |Affine.numerator (A u) (r u) (i u) (j u)|)) := by
    refine (hc.iteQ (ht.subQ (Run.oneQ E)) ht).congr fun _ ↦ ?_
    simp only [testingRankOrderPromises_aux_guess,Int.cast_ite,Int.cast_sub,Int.cast_one,Int.cast_min]
    simp only [← Int.cast_min,← Int.cast_max,← Int.cast_mul,← Int.cast_one (R := ℚ),
      ← Int.cast_sub,Int.cast_inj]
  have ha' := ha.subZ (Run.literalInt _ (-1))
  have move := (hz.eqZ ha).disj (hd.eqZ ha')
  have sel (u) := testingRankOrderPromises_aux_select rfl (hh u) (hb u) (hw u) (hne u)
  refine (testingRankOrderPromises_aux_check hs move).branch ?_ ?_
  · intro D l
    refine testingRankOrderPromises_aux_selected (l.silent hs) (hA.pull l) ((testingRankOrderPromises_aux_update hr hj hi).pull l) (ha.pull l)
      ((hr.indexAt hj).pull l) (hj.pull l) (fun _ ↦ h₁ _) ?_ ?_ ?_
    · intro u
      rw [Function.update_idem,Function.update_eq_self]
      exact h₀ _
    · intro u
      rw [Function.update_idem,Function.update_eq_self,hh]
      exact (hne _).symm
    exact fun u h ↦ (sel _ h).1 (by simpa using u.2)
  intro D l
  exact testingRankOrderPromises_aux_selected (l.silent hs) (hA.pull l) (hr.pull l) (ha.pull l)
    (hi.pull l) (hj.pull l) (fun _ ↦ h₀ _) (fun _ ↦ h₁ _) (fun u ↦ (hh u.1).trans_ne (hne _))
    fun u h ↦ (sel _ h).2 (by simpa using u.2)

private theorem testingRankOrderPromises_aux_full (hs : ∀ u, E.oracle u = silent)
    (hA : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun k ↦ (r u k).val))
    (hb : ∀ u, ((A u).submatrix (r u) id).det ≠ 0) :
    testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Full (A u)) := by
  obtain ⟨hd,hy⟩ := testingRankOrderPromises_aux_numerator hA hr hb
  refine (testingRankOrderPromises_aux_check hs (hd.eqZ (Run.literalInt E 1))).branch ?_ ?_
  · intro D l
    exact testingRankOrderPromises_aux_unitBasis (l.silent hs) (hA.pull l) (hr.pull l) fun u ↦ u.2
  intro D l
  have hg (u : {u // ¬ |((A u).submatrix (r u) id).det| = 1}) :
      1 < |((A u.1).submatrix (r u.1) id).det| :=
    lt_of_le_of_ne (Int.add_one_le_of_lt (abs_pos.mpr (hb _))) (Ne.symm u.2)
  refine testingRankOrderPromises_aux_scan (R := fun u x ↦ x ≠ 0 ∧ |x| ≠ |((A u.1).submatrix (r u.1) id).det|)
    (l.silent hs) (hy.pull l) (hr.len.pull l) ?_ ?_ ?_
  · intro V F π x b hx
    refine ((hx.eqZ (Run.literalInt F 0)).neg.conj
      (hx.absQ.eqQ (hd.pull (b.trans l))).neg).iff fun _ ↦ ?_
    rw [← Int.cast_abs,Int.cast_inj]
  · intro F b x y hx hy' hw
    have hz := ((((hy.pull (b.trans l)).line hx).entry hy').absQ.eqQ (Run.oneQ F))
    refine (testingRankOrderPromises_aux_check ((b.trans l).silent hs) hz).branch ?_ ?_
    · intro G c
      refine testingRankOrderPromises_aux_unitBasis ((c.trans b).trans l |>.silent hs) (hA.pull ((c.trans b).trans l))
        ((testingRankOrderPromises_aux_update (hr.pull (b.trans l)) hy' hx).pull c) ?_
      intro u
      rw [testingRankOrderPromises_aux_exchange (hb _)]
      have hu := u.2
      simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,← Int.cast_abs] at hu
      exact_mod_cast hu
    intro G c
    refine testingRankOrderPromises_aux_orient (((c.trans b).trans l).silent hs) (hA.pull ((c.trans b).trans l))
      (hr.pull ((c.trans b).trans l)) (hx.pull c) (hy'.pull c) (fun u ↦ hg u.1.1) ?_
      (fun u ↦ (hw u.1).2)
    intro u
    apply lt_of_le_of_ne (Int.add_one_le_of_lt (abs_pos.mpr (hw u.1).1))
    intro h
    apply u.2
    simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,← Int.cast_abs,h.symm,zero_add,Int.cast_one]
  intro F b
  exact testingRankOrderPromises_aux_constant F false fun u ↦
    iff_of_false (by decide) (testingRankOrderPromises_aux_noAlt rfl (hg u.1) u.2)

end

/-! ### Reduction to independent columns or independent rows -/

section

variable {p n s : ℕ} {A : Mat ℤ p n} {I : Fin s → Fin p} {J : Fin s → Fin n}

/-- For a rank-order block B, the row and column restrictions C,H satisfy
A = C B⁻¹ H. Take determinants before clearing the single denominator. -/
private theorem testingRankOrderPromises_aux_minor (hr : (overQ A).rank = s) (hb : (A.submatrix I J).det ≠ 0)
    (K : Fin s → Fin p) (L : Fin s → Fin n) :
    (A.submatrix K L).det * (A.submatrix I J).det =
      (A.submatrix K J).det * (A.submatrix I L).det := by
  let M := overQ A
  let C := M.submatrix id J
  let H := M.submatrix I id
  let B := M.submatrix I J
  have hn : IsUnit B.det := by
    change IsUnit (overQ (A.submatrix I J)).det
    rw [← Lattice.Inverse.detCast,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hb
  have he : LinearMap.range C.mulVecLin = LinearMap.range M.mulVecLin := by
    have hsub : LinearMap.range C.mulVecLin ≤ LinearMap.range M.mulVecLin := by
      rw [range_mulVecLin,range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨J i,rfl⟩
    apply Submodule.eq_of_le_of_finrank_le hsub
    change M.rank ≤ C.rank
    have h := rank_submatrix_le C I id
    change B.rank ≤ C.rank at h
    rw [rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hn),Fintype.card_fin] at h
    exact hr.le.trans h
  have hf : C * B⁻¹ * H = M := by
    ext i j
    obtain ⟨y,hy⟩ : ∃ y, C *ᵥ y = M.col j := by
      change M.col j ∈ LinearMap.range C.mulVecLin
      rw [he]
      exact ⟨Pi.single j 1,mulVec_single_one M j⟩
    have h : B *ᵥ y = H.col j := funext fun k ↦ congrFun hy (I k)
    have h' : (C * B⁻¹) *ᵥ H.col j = M.col j := by
      rw [← h,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul B hn,Matrix.mul_one,hy]
    exact congrFun h' i
  have hm : (M.submatrix K L).det * B.det =
      (M.submatrix K J).det * (M.submatrix I L).det := by
    conv_lhs => rw [← hf,submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul,det_mul,
      det_nonsing_inv,Ring.inverse_eq_inv]
    change ((M.submatrix K J).det * B.det⁻¹ * (M.submatrix I L).det) * B.det = _
    have := isUnit_iff_ne_zero.mp hn
    field_simp
  apply (Int.cast_inj (α := ℚ)).mp
  simp only [Int.cast_mul,Lattice.Inverse.detCast]
  exact hm

private theorem testingRankOrderPromises_aux_promise (hr : (overQ A).rank = s) :
    RankOrderPromise A ↔ ∃ a : ℤ, 3 ≤ a ∧
      ∀ (K : Fin s → Fin p) (L : Fin s → Fin n), Allowed a (A.submatrix K L).det := by
  unfold RankOrderPromise
  rw [hr]
  constructor
  · rintro ⟨a,ha,h⟩
    have hp : Admissible a := by simpa [Admissible,PermittedParameter] using ha
    obtain ⟨b,hb,he⟩ := hp.normalize
    rcases hb with rfl|hb
    · refine ⟨3,le_rfl,fun K L ↦ ?_⟩
      have hu := ((he _).mpr (h K L)).unit
      unfold Allowed
      simp only [← Int.natCast_natAbs] at hu ⊢
      omega
    exact ⟨b,hb,fun K L ↦ (he _).mpr (h K L)⟩
  rintro ⟨a,ha,h⟩
  exact ⟨a,by simp [PermittedParameter]; omega,h⟩

private theorem testingRankOrderPromises_aux_back (A : Mat ℤ p n) (I : Fin s → Fin p) (L : Fin s → Fin n) :
    ((A.submatrix I id)ᵀ.submatrix L id).det = (A.submatrix I L).det := by
  rw [← det_transpose,transpose_submatrix,transpose_transpose]
  rfl

private theorem testingRankOrderPromises_aux_either (hr : (overQ A).rank = s) (hb : (A.submatrix I J).det ≠ 0)
    (h : RankOrderPromise A) :
    testingRankOrderPromises_aux_Uniform (A.submatrix id J) |(A.submatrix I J).det| ∨
    testingRankOrderPromises_aux_Uniform (A.submatrix I id)ᵀ |(A.submatrix I J).det| := by
  obtain ⟨a,_,hm⟩ := (testingRankOrderPromises_aux_promise hr).mp h
  by_cases ht : testingRankOrderPromises_aux_Uniform (A.submatrix id J) |(A.submatrix I J).det|
  · exact .inl ht
  unfold testingRankOrderPromises_aux_Uniform at ht
  push Not at ht
  obtain ⟨K,hk,hd⟩ := ht
  change (A.submatrix K J).det ≠ 0 at hk
  change |(A.submatrix K J).det| ≠ |(A.submatrix I J).det| at hd
  right
  intro L hl
  rw [testingRankOrderPromises_aux_back] at hl ⊢
  have he := testingRankOrderPromises_aux_minor hr hb K L
  have hdvd := (testingRankOrderPromises_aux_coprime (hm I J) (hm K J) hb hk hd.symm).dvd_of_dvd_mul_left
    (show (A.submatrix I J).det ∣ (A.submatrix K J).det * (A.submatrix I L).det by
      rw [← he]; exact dvd_mul_left _ _)
  have hn : (A.submatrix K L).det ≠ 0 := left_ne_zero_of_mul (he.symm ▸ mul_ne_zero hk hl)
  have hh : |(A.submatrix I L).det| ≠ |(A.submatrix K L).det| := by
    intro e
    have he' := congrArg abs he
    rw [abs_mul,abs_mul,← e,mul_comm] at he'
    exact hd (mul_right_cancel₀ (abs_ne_zero.mpr hl) he'.symm)
  have hdvd' := (testingRankOrderPromises_aux_coprime (hm I L) (hm K L) hl hn hh).dvd_of_dvd_mul_left
    (show (A.submatrix I L).det ∣ (A.submatrix K L).det * (A.submatrix I J).det by
      rw [he]; exact dvd_mul_left _ _)
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact congrArg (Nat.cast : ℕ → ℤ)
    (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd') (Int.natAbs_dvd_natAbs.mpr hdvd))

private theorem testingRankOrderPromises_aux_transfer {m : ℕ} {B : Mat ℤ m s} (hr : (overQ A).rank = s)
    (hs : ∀ K : Fin s → Fin m, ∃ (I : Fin s → Fin p) (J : Fin s → Fin n), (B.submatrix K id).det = (A.submatrix I J).det)
    (ht : ∀ (K : Fin s → Fin p) (L : Fin s → Fin n), (A.submatrix K L).det ≠ 0 →
      ∃ R : Fin s → Fin m, |(A.submatrix K L).det| = |(B.submatrix R id).det|) :
    Primitive A ∧ RankOrderPromise A ↔ testingRankOrderPromises_aux_Full B := by
  rw [testingRankOrderPromises_aux_primitive hr,testingRankOrderPromises_aux_promise hr]
  constructor
  · rintro ⟨hp,a,ha,h⟩
    refine ⟨fun d hd ↦ hp d fun K L ↦ ?_,a,ha,fun R ↦ ?_⟩
    · by_cases hz : (A.submatrix K L).det = 0
      · rw [hz]; exact dvd_zero _
      obtain ⟨R,e⟩ := ht K L hz
      rw [← dvd_abs,e,dvd_abs]
      exact hd R
    obtain ⟨K,L,e⟩ := hs R
    rw [e]; exact h K L
  rintro ⟨hp,a,ha,h⟩
  refine ⟨fun d hd ↦ hp d fun R ↦ ?_,a,ha,fun K L ↦ ?_⟩
  · obtain ⟨K,L,e⟩ := hs R
    rw [e]; exact hd K L
  by_cases hz : (A.submatrix K L).det = 0
  · exact .inl hz
  obtain ⟨R,e⟩ := ht K L hz
  exact (h R).congr_abs e.symm

private theorem testingRankOrderPromises_aux_criterion (hr : (overQ A).rank = s) (hb : (A.submatrix I J).det ≠ 0) :
    Primitive A ∧ RankOrderPromise A ↔
      if testingRankOrderPromises_aux_Uniform (A.submatrix I id)ᵀ |(A.submatrix I J).det| then
        testingRankOrderPromises_aux_Full (A.submatrix id J)
      else testingRankOrderPromises_aux_Uniform (A.submatrix id J) |(A.submatrix I J).det| ∧
        testingRankOrderPromises_aux_Full (A.submatrix I id)ᵀ := by
  have x (h : testingRankOrderPromises_aux_Uniform (A.submatrix id J) |(A.submatrix I J).det|) :
      Primitive A ∧ RankOrderPromise A ↔ testingRankOrderPromises_aux_Full (A.submatrix I id)ᵀ := by
    refine testingRankOrderPromises_aux_transfer hr (fun L ↦ ⟨I,L,testingRankOrderPromises_aux_back A I L⟩) fun K L hn ↦ ⟨L,?_⟩
    have he := testingRankOrderPromises_aux_minor hr hb K L
    have hk := left_ne_zero_of_mul (he ▸ mul_ne_zero hn hb)
    rw [testingRankOrderPromises_aux_back]
    apply mul_right_cancel₀ (abs_ne_zero.mpr hb)
    rw [← abs_mul,he,abs_mul,show |(A.submatrix K J).det| = _ from h K hk,mul_comm]
  have y (h : testingRankOrderPromises_aux_Uniform (A.submatrix I id)ᵀ |(A.submatrix I J).det|) :
      Primitive A ∧ RankOrderPromise A ↔ testingRankOrderPromises_aux_Full (A.submatrix id J) := by
    refine testingRankOrderPromises_aux_transfer hr (fun K ↦ ⟨K,J,rfl⟩) fun K L hn ↦ ⟨K,?_⟩
    have he := testingRankOrderPromises_aux_minor hr hb K L
    have hl := right_ne_zero_of_mul (he ▸ mul_ne_zero hn hb)
    have he' := h L (by rw [testingRankOrderPromises_aux_back]; exact hl)
    rw [testingRankOrderPromises_aux_back] at he'
    apply mul_right_cancel₀ (abs_ne_zero.mpr hb)
    rw [← abs_mul,he,abs_mul,he']
    rfl
  split
  · exact y ‹_›
  rename_i hn
  constructor
  · intro h
    have hx := (testingRankOrderPromises_aux_either hr hb h.2).resolve_right hn
    exact ⟨hx,(x hx).mp h⟩
  exact fun h ↦ (x h.1).mpr h.2

private theorem testingRankOrderPromises_aux_loose (hr : (overQ A).rank = s) (hb : (A.submatrix I J).det ≠ 0) :
    RankOrderPromise A ↔ (Primitive A ∧ RankOrderPromise A) ∨
      (|(A.submatrix I J).det| ≠ 2 ∧ testingRankOrderPromises_aux_Uniform (A.submatrix id J) |(A.submatrix I J).det| ∧
        testingRankOrderPromises_aux_Uniform (A.submatrix I id)ᵀ |(A.submatrix I J).det|) := by
  constructor
  · intro h
    by_cases hp : Primitive A
    · exact .inl ⟨hp,h⟩
    obtain ⟨a,ha,hm⟩ := (testingRankOrderPromises_aux_promise hr).mp h
    have hs (K : Fin s → Fin p) (L : Fin s → Fin n) (hk : (A.submatrix K L).det ≠ 0) :
        |(A.submatrix K L).det| = |(A.submatrix I J).det| := by
      by_contra hne
      apply hp
      refine (testingRankOrderPromises_aux_primitive hr).mpr fun d hd ↦ ?_
      obtain ⟨b,c,e⟩ := testingRankOrderPromises_aux_coprime (hm K L) (hm I J) hk hb hne
      rw [← e]
      exact dvd_add (dvd_mul_of_dvd_right (hd _ _) _) (dvd_mul_of_dvd_right (hd _ _) _)
    refine .inr ⟨(hm I J).small (.inr ha),fun K ↦ hs K J,fun L ↦ ?_⟩
    rw [testingRankOrderPromises_aux_back]; exact hs I L
  rintro (h|⟨hd,hx,hy⟩)
  · exact h.2
  let d := |(A.submatrix I J).det|
  refine (testingRankOrderPromises_aux_promise hr).mpr ⟨max 3 d,le_max_left _ _,fun K L ↦ ?_⟩
  by_cases hn : (A.submatrix K L).det = 0
  · exact .inl hn
  have he := testingRankOrderPromises_aux_minor hr hb K L
  have hz := he ▸ mul_ne_zero hn hb
  have h₁ : |(A.submatrix K J).det| = d := hx K (left_ne_zero_of_mul hz)
  have h₂ := hy L (by rw [testingRankOrderPromises_aux_back]; exact right_ne_zero_of_mul hz)
  rw [testingRankOrderPromises_aux_back] at h₂
  have hh : |(A.submatrix K L).det| = d := by
    apply mul_right_cancel₀ (abs_ne_zero.mpr hb)
    rw [← abs_mul,he,abs_mul,h₁,h₂]
  have hd' : 0 < d := abs_pos.mpr hb
  change d ≠ 2 at hd
  rcases lt_or_ge d 3 with h|h
  · exact .inr (.inl (by omega))
  exact .inr (.inr (.inl (by rw [hh,max_eq_right h,abs_of_pos hd'])))

end

private theorem testingRankOrderPromises_aux_test {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)}
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    testingRankOrderPromises_aux_Check E (fun u ↦ Primitive (A u) ∧ RankOrderPromise (A u)) ∧
    testingRankOrderPromises_aux_Check E (fun u ↦ RankOrderPromise (A u)) := by
  let s := fun u ↦ (overQ (A u)).rank
  have ht : SP E (fun u ↦ .mat (overQ (A u))ᵀ) :=
    hn.vec fun _ l hj ↦ (ha.pull l).matrixColumn hj
  let J := fun u ↦ Greedy.order (overQ (A u))ᵀ ∅ (rank_transpose _)
  have hj : SP E (fun u ↦ .indices fun k ↦ (J u k).val) :=
    ht.greedyOrder hn.empty fun _ ↦ rank_transpose _
  let C := fun u ↦ (A u).submatrix id (J u)
  have hc : SP E (fun u ↦ .mat (overQ (C u))) := ha.pickColumns hj
  have hr (u) : (overQ (C u)).rank = s u := by
    have hli : LinearIndependent ℚ (overQ (C u)).col :=
      (Greedy.order_spec (overQ (A u))ᵀ ∅ (rank_transpose _)).2
    rw [Matrix.rank,range_mulVecLin,finrank_span_eq_card hli,Fintype.card_fin]
  let I := fun u ↦ Greedy.order (overQ (C u)) ∅ (hr u)
  have hi := hc.greedyOrder ha.len.empty hr
  let H := fun u ↦ ((A u).submatrix (I u) id)ᵀ
  have hh : SP E (fun u ↦ .mat (overQ (H u))) := ht.pickColumns hi
  have hb (u) : ((A u).submatrix (I u) (J u)).det ≠ 0 := testingRankOrderPromises_aux_basis (hr u)
  have hb' (u) : ((H u).submatrix (J u) id).det ≠ 0 :=
    (testingRankOrderPromises_aux_back (A u) (I u) (J u)).trans_ne (hb u)
  have hx := testingRankOrderPromises_aux_uniform hs hc hi (fun u ↦ testingRankOrderPromises_aux_basis (hr u))
  have hy : testingRankOrderPromises_aux_Check E (fun u ↦ testingRankOrderPromises_aux_Uniform (H u) |((A u).submatrix (I u) (J u)).det|) :=
    (testingRankOrderPromises_aux_uniform hs hh hj hb').iff fun u ↦ by rw [show ((H u).submatrix (J u) id).det = _
      from testingRankOrderPromises_aux_back (A u) (I u) (J u)]
  have hf := testingRankOrderPromises_aux_full hs hc hi (fun u ↦ testingRankOrderPromises_aux_basis (hr u))
  have hg := testingRankOrderPromises_aux_full hs hh hj hb'
  have hp : testingRankOrderPromises_aux_Check E (fun u ↦ Primitive (A u) ∧ RankOrderPromise (A u)) := by
    refine hy.split ((hf.restrict _).iff fun u ↦ ?_) (((hx.conj hg).restrict _).iff fun u ↦ ?_)
    · rw [testingRankOrderPromises_aux_criterion rfl (hb u.1),ite_eq_left u.2]
    rw [testingRankOrderPromises_aux_criterion rfl (hb u.1),ite_eq_right u.2]
    exact Iff.rfl
  have hd := (testingRankOrderPromises_aux_numerator hc hi (fun u ↦ testingRankOrderPromises_aux_basis (hr u))).1
  have he := testingRankOrderPromises_aux_check hs (hd.eqZ (Run.literalInt E 2)).neg
  exact ⟨hp,(hp.disj (he.conj (hx.conj hy))).iff fun u ↦ (testingRankOrderPromises_aux_loose rfl (hb u)).symm⟩

/-! ### Starting with the column count and the array alone -/

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)}

private theorem testingRankOrderPromises_aux_zero {m k : ℕ} :
    Primitive (0 : Mat ℤ m k) ∧ RankOrderPromise (0 : Mat ℤ m k) := by
  have hr : (overQ (0 : Mat ℤ m k)).rank = 0 := by simp [overQ]
  rw [testingRankOrderPromises_aux_primitive hr,testingRankOrderPromises_aux_promise hr]
  constructor
  · intro d hd
    simpa only [det_isEmpty] using hd Fin.elim0 Fin.elim0
  exact ⟨3,le_rfl,fun _ _ ↦ .inr (.inl (by rw [det_isEmpty,abs_one]))⟩

/-- With no rows, the column count compared to itself gives acceptance.
Otherwise the last row index supplies the discrete unit. It suffices to scan
for zero before obtaining the rational unit by division. -/
private theorem testingRankOrderPromises_aux_start {P : ∀ {m k : ℕ}, Mat ℤ m k → Prop}
    (hsrc : E.src = fun u ↦ Value.pair (.idx (n u)) (.integerMatrix (A u)))
    (hs : ∀ u, E.oracle u = silent) (hz : ∀ m k, P (0 : Mat ℤ m k))
    (h : ∀ {V : Type} {D : Env V} {p n : V → ℕ} {B : ∀ u, Mat ℤ (p u) (n u)},
      (∀ u, D.oracle u = silent) → SP D (fun u ↦ .mat (overQ (B u))) →
        SP D (fun u ↦ .idx (n u)) → testingRankOrderPromises_aux_Check D (fun u ↦ P (B u))) :
    Act E (fun u ↦ .bit (decide (P (A u)))) := by
  have arg := Act.arg E hsrc
  refine arg.snd.len.byZero ?_ ?_
  · let D := E.on fun u ↦ p u = 0
    have he (u : {u // p u = 0}) : P (A u.1) := by
      have h0 : A u.1 = 0 := Matrix.ext fun i _ ↦ ((Fin.pos i).ne' u.2).elim
      rw [h0]
      exact hz _ _
    simp_rw [decide_eq_true (he _)]
    have hd : D.src = fun u ↦ Value.pair (.idx (n u.1)) (.integerMatrix (A u.1)) :=
      funext fun u ↦ congrFun hsrc u.1
    exact (Act.arg D hd).fst.bool true
  let D := E.on fun u ↦ ¬ p u = 0
  have hd : D.src = fun u ↦ Value.pair (.idx (n u.1)) (.integerMatrix (A u.1)) :=
    funext fun u ↦ congrFun hsrc u.1
  have hd' : ∀ u, D.oracle u = silent := fun u ↦ hs u.1
  have src := Act.arg D hd
  obtain ⟨_,pad⟩ := src.fst.pair (src.snd.pair src.fst)
  have init := pad.comp (Seed.Integral.start (fun u ↦ Nat.pos_of_ne_zero u.2) pad.out)
  have same : Act D D.src := by rw [hd]; exact src
  obtain ⟨_,copy⟩ := same
  have start := (init.comp init.out.first).pair copy
  have input : Seed.SP D (fun u ↦ .pair (.idx (n u.1)) (.integerMatrix (A u.1))) :=
    (Seed.Run.arg D).congr fun u ↦ congrFun hd u
  obtain ⟨_,test⟩ := Seed.Integral.discrete hd' (matrixIsZero input.fst input.snd)
  let C := fun u : {u // ¬ p u = 0} ↦ A u.1 = 0
  suffices ∃ q, Seed.Integral.Runs D.N D.pre (fun u ↦ .pair (Seed.seed false) (D.src u)) q
      (fun u ↦ .bit (decide (P (A u.1)))) by
    obtain ⟨_,run⟩ := this
    exact ⟨_,start.comp run⟩
  refine Seed.Integral.split (E := D) (C := C) test ?_ ?_
  · refine Seed.Integral.discrete (fun u ↦ hd' u.1) ((Seed.Run.yes _).congr fun u ↦ ?_)
    have he : A u.1.1 = 0 := u.2
    simp [he,hz]
  let l := Seed.liftOn D fun u ↦ ¬ C u
  obtain ⟨_,prepare⟩ := Seed.Integral.discrete (fun u ↦ hd' u.1)
    (seedFromMatrix (input.fst.pull l) (input.snd.pull l) (fun u ↦ u.2))
  let F := D.on fun u ↦ ¬ C u
  have hi : SP F (fun u ↦ .pair (.idx (n u.1.1)) (.mat (overQ (A u.1.1)))) :=
    (Run.arg F).congr fun u ↦ congrFun hd u.1
  obtain ⟨_,run⟩ := h (fun u ↦ hd' u.1) hi.snd hi.fst
  exact ⟨_,prepare.comp run⟩

end

private theorem testingRankOrderPromises_aux_finish {P : ∀ {m k : ℕ}, Mat ℤ m k → Prop}
    (hz : ∀ m k, P (0 : Mat ℤ m k))
    (h : ∀ {V : Type} {D : Env V} {p n : V → ℕ} {B : ∀ u, Mat ℤ (p u) (n u)},
      (∀ u, D.oracle u = silent) → SP D (fun u ↦ .mat (overQ (B u))) →
        SP D (fun u ↦ .idx (n u)) → testingRankOrderPromises_aux_Check D (fun u ↦ P (B u))) :
    Tests P := by
  have run := testingRankOrderPromises_aux_start (E := Testing.Integral.env)
    (A := Testing.Integral.A) (P := P) rfl (fun _ ↦ rfl) hz h
  obtain ⟨q,d,e,he⟩ := Act.finish (N := Testing.Integral.dim)
    (src := Testing.Integral.input) (h := Testing.Integral.words)
    (accept := fun x out ↦ ∃ b, out = .bit b ∧ (b = true ↔ P x.A)) run
    fun _ ↦ ⟨_,rfl,decide_eq_true_iff⟩
  exact ⟨q,d,e,fun {p n} A ↦ he ⟨p,n,A⟩⟩

/-- Proposition 15.8 (Testing the rank-order promises).
Test whether all rank-order minors lie in S(a) for some permitted integer a, as in
Corollary 15.7, and test the promise of Theorem 15.6, which additionally requires gcd one.
Both tests run in deterministic strongly polynomial time given only the integral matrix. -/
theorem testingRankOrderPromises :
    Tests (fun A ↦ Primitive A ∧ RankOrderPromise A) ∧ Tests RankOrderPromise := by
  constructor
  · exact testingRankOrderPromises_aux_finish (P := fun A ↦ Primitive A ∧ RankOrderPromise A)
      (fun _ _ ↦ testingRankOrderPromises_aux_zero) fun hs ha hn ↦ (testingRankOrderPromises_aux_test hs ha hn).1
  exact testingRankOrderPromises_aux_finish (P := RankOrderPromise) (fun _ _ ↦ testingRankOrderPromises_aux_zero.2)
    fun hs ha hn ↦ (testingRankOrderPromises_aux_test hs ha hn).2

end GroupConstrainedIP
end GroupOptimization
