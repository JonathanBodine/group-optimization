import GroupOptimization.GroupConstrainedIP.Programs.Answers
import GroupOptimization.GroupConstrainedIP.TotalUnimodularity

/-!
# Corollary 5.4. Inequalities and coordinate bounds
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

open Matrix GroupSFM InequalityIP
open scoped Classical

section

variable {n p : ℕ}

private def inequalitiesAndCoordinateBounds_aux_back (y : Vec ℤ (n + p)) : Vec ℤ p :=
  y ∘ Fin.natAdd n

local notation "front" => AnswerProjection.front
local notation "back" => inequalitiesAndCoordinateBounds_aux_back

/-- Append one unit column per row. On a flagged row both bounds of the slack are zero. -/
private def inequalitiesAndCoordinateBounds_aux_slack (I : Trial) : Center.Data where
  p := I.base.p
  n := I.base.n + I.base.p
  L := ⟨I.base.L.m, I.base.L.G, I.base.L.add, I.base.L.e,
    Fin.append I.base.L.γ 0, I.base.L.r⟩
  sys := ⟨(I.base.sys.T.fromCols 1).submatrix id finSumFinEquiv.symm, I.base.sys.b,
    Fin.append I.base.sys.lower (fun _ ↦ some 0),
    Fin.append I.base.sys.upper (fun i ↦ if I.eqRow i then some 0 else none)⟩
  c := ⟨Fin.append I.base.c.num 0, Fin.append I.base.c.den (fun _ ↦ 1), by
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨I.base.c.pos, fun _ ↦ Nat.one_pos⟩⟩

local notation "slackIP" => inequalitiesAndCoordinateBounds_aux_slack

private theorem inequalitiesAndCoordinateBounds_aux_tu (I : Trial)
    (h : TotallyUnimodular I.problem.A) : TotallyUnimodular (slackIP I).sys.T :=
  h.fromCols_one.submatrix id finSumFinEquiv.symm

private theorem inequalitiesAndCoordinateBounds_aux_mul (I : Trial)
    (y : Vec ℤ (I.base.n + I.base.p)) :
    (slackIP I).sys.T *ᵥ y = I.problem.A *ᵥ front y + back y := by
  change ((I.problem.A.fromCols 1).submatrix id finSumFinEquiv.symm) *ᵥ y = _
  rw [submatrix_mulVec_equiv, fromCols_mulVec, one_mulVec]
  rfl

private theorem inequalitiesAndCoordinateBounds_aux_eval {G : Type} [AddCommGroup G]
    (a : Vec G n) (y : Vec ℤ (n + p)) :
    evaluate (Fin.append a (0 : Vec G p)) y = evaluate a (front y) := by
  simp only [evaluate, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
  rfl

private theorem inequalitiesAndCoordinateBounds_aux_cost (I : Trial)
    (y : Vec ℤ (I.base.n + I.base.p)) :
    evaluate (slackIP I).c.val y = evaluate I.problem.c (front y) := by
  have eq : (slackIP I).c.val = Fin.append I.base.c.val (0 : Vec ℚ I.base.p) := by
    dsimp only [inequalitiesAndCoordinateBounds_aux_slack]
    rw [funext_iff, Fin.forall_fin_add]
    simp [Fractions.val]
  rw [eq]
  exact inequalitiesAndCoordinateBounds_aux_eval I.base.c.val y

private theorem inequalitiesAndCoordinateBounds_aux_row (x s b : ℤ) (e : Bool) :
    x + s = b ∧ 0 ≤ s ∧ (∀ u : ℤ, (if e then some 0 else none) = some u → s ≤ u) ↔
      x ≤ b ∧ (e → x = b) ∧ s = b - x := by
  cases e <;> simp <;> omega

private theorem inequalitiesAndCoordinateBounds_aux_feasible (I : Trial)
    (y : Vec ℤ (I.base.n + I.base.p)) :
    (slackIP I).problem.Feasible y ↔
      I.problem.Feasible (front y) ∧ back y = I.problem.b - I.problem.A *ᵥ front y := by
  change (((slackIP I).sys.T *ᵥ y = I.base.sys.b ∧
    Within (slackIP I).sys.lower (slackIP I).sys.upper y) ∧
    evaluate (Fin.append I.base.L.γ (0 : Vec I.base.L.G I.base.p)) y = I.base.L.r) ↔ _
  rw [inequalitiesAndCoordinateBounds_aux_mul, inequalitiesAndCoordinateBounds_aux_eval]
  simp only [inequalitiesAndCoordinateBounds_aux_slack, Within, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right,
    Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨⟨he, ⟨hl, hs⟩, hu, ht⟩, hg⟩
    have h (i) := (inequalitiesAndCoordinateBounds_aux_row _ _ _ (I.eqRow i)).mp
      ⟨congrFun he i, hs i, ht i⟩
    exact ⟨⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, ⟨hl, hu⟩, hg⟩, funext fun i ↦ (h i).2.2⟩
  · rintro ⟨⟨ha, he, ⟨hl, hu⟩, hg⟩, hs⟩
    have h (i) := (inequalitiesAndCoordinateBounds_aux_row _ _ _ (I.eqRow i)).mpr
      ⟨ha i, he i, congrFun hs i⟩
    exact ⟨⟨funext fun i ↦ (h i).1, ⟨hl, fun i ↦ (h i).2.1⟩, hu,
      fun i ↦ (h i).2.2⟩, hg⟩

private theorem inequalitiesAndCoordinateBounds_aux_direction (I : Trial)
    (d : Vec ℤ (I.base.n + I.base.p))
    (h : (slackIP I).sys.Recession d ∧ evaluate (slackIP I).L.γ d = 0) :
    I.problem.Direction (front d) := by
  obtain ⟨⟨he, hl, hu⟩, hg⟩ := h
  rw [inequalitiesAndCoordinateBounds_aux_mul] at he
  simp only [inequalitiesAndCoordinateBounds_aux_slack, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right, Option.some.injEq, forall_eq'] at hl hu
  have row (i) : (I.problem.A *ᵥ front d) i ≤ 0 ∧
      (I.eqRow i → (I.problem.A *ᵥ front d) i = 0) := by
    have eq : (I.problem.A *ᵥ front d) i + back d i = 0 := congrFun he i
    have lo : 0 ≤ back d i := hl.2 i
    refine ⟨by omega, fun hi ↦ ?_⟩
    have up : back d i ≤ 0 := hu.2 i 0 (by simp [hi])
    omega
  exact ⟨fun i ↦ (row i).1, fun i ↦ (row i).2, ⟨hl.1, hu.1⟩,
    (inequalitiesAndCoordinateBounds_aux_eval I.base.L.γ d).symm.trans hg⟩

local notation "projAns" => AnswerProjection.project

private theorem inequalitiesAndCoordinateBounds_aux_correct (I : Trial)
    (a : Answer (I.base.n + I.base.p)) (ha : (slackIP I).problem.Correct a) :
    I.problem.Correct (projAns a) := by
  let extend := fun x ↦ Fin.append x (I.problem.b - I.problem.A *ᵥ x)
  have first (x) : front (extend x) = x := funext fun _ ↦ Fin.append_left ..
  have lift (x) (hx : I.problem.Feasible x) : (slackIP I).problem.Feasible (extend x) := by
    rw [inequalitiesAndCoordinateBounds_aux_feasible, first]
    exact ⟨hx, funext fun i ↦ Fin.append_right _ _ i⟩
  cases a with
  | infeasible => exact fun x hx ↦ ha _ (lift x hx)
  | optimal y =>
    refine ⟨((inequalitiesAndCoordinateBounds_aux_feasible I y).mp ha.1).1, fun x hx ↦ ?_⟩
    have le : evaluate (slackIP I).c.val y ≤ evaluate (slackIP I).c.val (extend x) :=
      ha.2 _ (lift x hx)
    rwa [inequalitiesAndCoordinateBounds_aux_cost, inequalitiesAndCoordinateBounds_aux_cost,
      first] at le
  | unbounded y d =>
    exact ⟨((inequalitiesAndCoordinateBounds_aux_feasible I y).mp ha.1).1,
      inequalitiesAndCoordinateBounds_aux_direction I d ha.2.1,
      (inequalitiesAndCoordinateBounds_aux_cost I d).symm.trans_lt ha.2.2⟩

open Certificates

section

variable {Ω : Type*} {E : Env Ω} {I : Ω → Trial}

/-- Form the extra columns row by row in the same order as the row flags. -/
private theorem inequalitiesAndCoordinateBounds_aux_matrix {m k : Ω → ℕ}
    {A : ∀ u, Mat ℤ (m u) (k u)} (h : SP E (fun u ↦ .integerMatrix (A u))) :
    SP E (fun u ↦ .integerMatrix
      (((A u).fromCols (1 : Mat ℤ (m u) (m u))).submatrix id finSumFinEquiv.symm)) := by
  have unit : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (m u) (m u))) :=
    h.len.identityMatrix.congr fun u ↦ congrArg Value.mat
      (show _ = overQ (1 : Mat ℤ (m u) (m u)) by ext; simp [overQ, Matrix.one_apply])
  refine h.len.vec fun D l hi ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) hi
  have extra := (unit.pull l).get (i := fun i ↦ i.2) hi
  refine (appendProgram (E := D) (b := fun i ↦ A i.1 i.2)
    (d := fun i ↦ (1 : Mat ℤ (m i.1) (m i.1)) i.2) row extra).congr fun i ↦ ?_
  apply congrArg Value.integerVector
  funext j
  induction j using Fin.addCases <;> simp

private theorem inequalitiesAndCoordinateBounds_aux_prepare
    (h : SP E (fun u ↦ (I u).input)) :
    SP E (fun u ↦ (slackIP (I u)).input) := by
  have hp := h.snd.len
  have ht := h.fst.fst
  have hz : SP E (fun u ↦ .labels (I u).base.L.e (0 : Vec (I u).base.L.G (I u).base.p)) :=
    hp.vec fun _ l _ ↦ (Run.labellingGroup (L := fun u ↦ (I u).base.L) ht).fst.pull l
  have labels := Run.concat (U := fun u ↦ (I u).base.L.G)
    (encode := fun u ↦ Value.groupIndex (I u).base.L.e)
    (x := fun u ↦ (I u).base.L.γ) (y := fun u ↦ (0 : Vec (I u).base.L.G (I u).base.p))
    ht.snd.fst hz
  have lab := ht.fst.both (labels.both ht.snd.snd)
  have mat := inequalitiesAndCoordinateBounds_aux_matrix (A := fun u ↦ (I u).base.sys.T)
    h.fst.snd.fst
  have hb := h.fst.snd.snd
  have lo := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).base.sys.lower) (n := fun u ↦ (I u).base.p)
    (y := fun _ _ ↦ some 0) hb.snd.fst
    (hp.vec fun D _ _ ↦ ((Run.yes D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint])
  have up := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).base.sys.upper) (n := fun u ↦ (I u).base.p)
    (y := fun u i ↦ if (I u).eqRow i then some 0 else none) hb.snd.snd.fst
    (hp.vec fun D l hi ↦ by
      have flag := (h.snd.pull l).get (i := fun i ↦ i.2) hi
      refine (flag.both (Run.zeroQ D)).congr fun i ↦ ?_
      cases (I i.1).eqRow i.2 <;> simp [Value.endpoint])
  have hc := hb.snd.snd.snd
  have num := appendProgram (b := fun u ↦ (I u).base.c.num)
    (d := fun u ↦ (0 : Vec ℤ (I u).base.p)) hc.fst (zeroProgram hp)
  have den := Run.concat (U := fun _ ↦ ℕ) (encode := fun _ i ↦ .rat i)
    (x := fun u ↦ (I u).base.c.den) (y := fun _ _ ↦ 1) (n := fun u ↦ (I u).base.p) hc.snd
    (hp.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp)
  exact lab.both (mat.both (hb.fst.both (lo.both (up.both (num.both den)))))

end

/-- If there are no variables, the numerator array is the unique candidate.
No positive denominator is available in this case. -/
private def inequalitiesAndCoordinateBounds_aux_empty (I : Trial) : Answer I.base.n :=
  if (I.base.L.e.symm 0).val = (I.base.L.e.symm I.base.L.r).val ∧
      (∀ i, 0 ≤ I.base.sys.b i) ∧ (∀ i, I.eqRow i → 0 = I.base.sys.b i)
  then .optimal I.base.c.num else .infeasible

local notation "emptyAns" => inequalitiesAndCoordinateBounds_aux_empty

private theorem inequalitiesAndCoordinateBounds_aux_emptyCorrect (I : Trial) (h : I.base.n = 0) :
    I.problem.Correct (emptyAns I) := by
  have unique (x y : Vec ℤ I.base.n) : x = y := funext fun j ↦ by have := j.isLt; omega
  have iff (x : Vec ℤ I.base.n) : I.problem.Feasible x ↔
      (I.base.L.e.symm 0).val = (I.base.L.e.symm I.base.L.r).val ∧
      (∀ i, 0 ≤ I.base.sys.b i) ∧ (∀ i, I.eqRow i → 0 = I.base.sys.b i) := by
    have box : Within I.base.sys.lower I.base.sys.upper (0 : Vec ℤ I.base.n) := by
      constructor <;> intro i <;> have := i.isLt <;> omega
    rw [unique x 0]
    simp only [Inequalities.Feasible, Trial.problem, mulVec_zero, box, evaluate, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, Pi.le_def, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
    tauto
  unfold inequalitiesAndCoordinateBounds_aux_empty
  split
  · rename_i ok
    refine ⟨(iff _).mpr ok, fun y _ ↦ ?_⟩
    rw [unique y I.base.c.num]
  rename_i hn
  exact fun x hx ↦ hn ((iff x).mp hx)

private theorem inequalitiesAndCoordinateBounds_aux_emptyProgram
    {Ω : Type*} {E : Env Ω} {I : Ω → Trial}
    (hs : ∀ u, E.oracle u = silent) (he : E.src = fun u ↦ (I u).input) :
    Act E (fun u ↦ .ipAnswer (emptyAns (I u))) := by
  have arg : Act E (fun u ↦ (I u).input) := Act.arg E he
  have h : Seed.SP E (fun u ↦ (I u).input) := (Seed.Run.arg E).congr (congrFun he)
  have l := h.fst.fst
  have group := (Seed.labellingGroup (L := fun u ↦ (I u).base.L) l).fst.eq l.snd.snd
  have b := h.fst.snd.snd.fst
  have rhs : Seed.SP E (fun u ↦ .bit (decide (∀ i, 0 ≤ (I u).base.sys.b i))) := by
    refine b.len.all (R := fun u i ↦ 0 ≤ (I u).base.sys.b i) fun _ r hi ↦ ?_
    have t := (b.pull r).get (i := fun i ↦ i.2) hi
    exact ((t.subQ t).leQ t).iff fun _ ↦ by simp
  have eq : Seed.SP E (fun u ↦ .bit (decide (∀ i, (I u).eqRow i → 0 = (I u).base.sys.b i))) := by
    refine b.len.all (R := fun u i ↦ (I u).eqRow i → 0 = (I u).base.sys.b i) fun _ r hi ↦ ?_
    have t := (b.pull r).get (i := fun i ↦ i.2) hi
    have flag := (h.snd.pull r).get (i := fun i ↦ i.2) hi
    exact flag.holds.imp (((t.subQ t).eqQ t).iff fun _ ↦ by
      simp only [sub_self]
      rw [eq_comm, Int.cast_eq_zero, eq_comm])
  have test := group.conj (rhs.conj eq)
  have yes := (Seed.Run.yes E).both ((Seed.Run.no E).both h.fst.snd.snd.snd.snd.snd.fst)
  have no := (Seed.Run.no E).both (Seed.Run.no E)
  have out : Seed.SP E (fun u ↦ .ipAnswer (emptyAns (I u))) := by
    refine (test.ite yes no).congr fun u ↦ ?_
    unfold inequalitiesAndCoordinateBounds_aux_empty
    split <;> rfl
  obtain ⟨_, tab⟩ := arg.fst.fst.fst
  obtain ⟨_, same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).base.L.e.symm 0).pos) pad.out)
  obtain ⟨_, run⟩ := Seed.Integral.discrete hs out
  rw [he] at run
  exact ⟨_, ((init.comp init.out.first).pair same).comp run⟩

private theorem inequalitiesAndCoordinateBounds_aux_words :
    Time Trial.size (fun I ↦ I.input.words) := by
  let rows (I : Trial) : StrictIP.Data :=
    ⟨I.base.p, I.base.n, I.base.L, I.base.sys.T, I.base.sys.b, I.base.c⟩
  have hr : Time Trial.size (fun I ↦ (rows I).input.words) := Rows.words.pull rows
  have hn : Time Trial.size (fun I ↦ I.base.n) :=
    Small.base.mono fun I ↦ by unfold Trial.size Center.Data.size; omega
  have hp : Time Trial.size (fun I ↦ I.base.p) :=
    Small.base.mono fun I ↦ by unfold Trial.size Center.Data.size; omega
  have ends := ((hn.mul (.const 3)).add hn).add (.const 1)
  have flags := (hp.add hp).add (.const 1)
  refine (((hr.add (ends.add ends)).add flags).add (.const 3)).mono fun I ↦ ?_
  have eq (v : Fin I.base.n → Option ℤ) : (Value.ends v).words = I.base.n * 3 + I.base.n + 1 := by
    simp [Value.ends, Value.endpoint, Value.words]
  simp only [rows, Trial.input, Center.Data.input, StrictIP.Data.input, Value.words, eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- The width of the input to Theorem 1.1 is bounded before running the solver. -/
private theorem inequalitiesAndCoordinateBounds_aux_width :
    ∃ b : ℕ, ∀ I : Trial, (slackIP I).input.width ≤ (I.size + I.input.width + 2)^b := by
  let E := make Trial.size Trial.input inequalitiesAndCoordinateBounds_aux_words
  have h : SP E Trial.input := Run.arg E
  obtain ⟨b, _, _, he, _, hw⟩ := (inequalitiesAndCoordinateBounds_aux_prepare
    (E := E) (I := id) h).width
  refine ⟨b, fun I ↦ ?_⟩
  exact (hw I I.input.width
    ⟨le_rfl, (WithLiterals.Exec.silent (he I)).2.le.trans (Nat.zero_le _)⟩).2

/-- Include the cost of the equation solver in the allowances for processing its reply.
Neither allowance is part of the program's input. -/
private structure inequalitiesAndCoordinateBounds_aux_Trace (q : ICode) where
  I : Trial
  t : Cost
  a : Answer (I.base.n + I.base.p)
  run : I.base.n ≠ 0 → IExec q (slackIP I).input t (.ipAnswer a)

local notation "SlackTrace" => inequalitiesAndCoordinateBounds_aux_Trace

private def inequalitiesAndCoordinateBounds_aux_env (q : ICode) : Env (SlackTrace q) where
  oracle := fun _ ↦ silent
  N := fun u ↦ u.I.size + u.t.time
  src := fun u ↦ u.I.input
  pre := fun u B ↦ u.I.input.width + u.t.bits ≤ B
  words := by
    obtain ⟨d, hd⟩ := inequalitiesAndCoordinateBounds_aux_words.bound
    exact ⟨d, fun u _ _ ↦ (hd u.I).trans (Nat.pow_le_pow_left (by dsimp; omega) _)⟩
  width := Small.budget fun _ _ h ↦ (Nat.le_add_right ..).trans h

private def inequalitiesAndCoordinateBounds_aux_output {q : ICode} (u : SlackTrace q) :
    Answer u.I.base.n :=
  if u.I.base.n = 0 then emptyAns u.I else projAns u.a

local notation "slackEnv" => inequalitiesAndCoordinateBounds_aux_env
local notation "slackOut" => inequalitiesAndCoordinateBounds_aux_output

private theorem inequalitiesAndCoordinateBounds_aux_assemble (q : ICode) :
    Act (slackEnv q) (fun u ↦ .ipAnswer (slackOut u)) := by
  let E := slackEnv q
  let C := fun u : SlackTrace q ↦ u.I.base.n = 0
  have h : Act E (fun u ↦ u.I.input) := Act.arg _ rfl
  apply h.fst.fst.snd.fst.len.byZero
  · have he (u : {u // C u}) : slackOut u.1 = emptyAns u.1.I := ite_eq_left u.2
    simp only [he]
    exact inequalitiesAndCoordinateBounds_aux_emptyProgram
      (E := E.on C) (I := fun u ↦ u.val.I) (fun _ ↦ rfl) rfl
  let D := E.on fun u ↦ ¬ C u
  let I := fun u : {u // ¬ C u} ↦ u.val.I
  have pos (u) : 0 < (I u).base.n := Nat.pos_of_ne_zero u.property
  have arg : Act D (fun u ↦ (I u).input) := Act.arg _ rfl
  have pre : Act D (fun u ↦ (slackIP (I u)).input) := by
    apply Act.begin (E := D) (fun _ ↦ rfl) arg arg.fst.snd.snd.snd.snd.snd pos
    exact inequalitiesAndCoordinateBounds_aux_prepare (I := I) (Run.arg D)
  have call : Seed.Integral.Runs D.N D.pre (fun u ↦ (slackIP (I u)).input) q
      (fun u ↦ .ipAnswer u.val.a) :=
    ⟨fun u ↦ u.val.t, fun u ↦ u.val.run u.property, Small.base.mono (fun _ ↦ Nat.le_add_left ..),
      Small.budget fun _ _ ht ↦ (Nat.le_add_left ..).trans ht⟩
  obtain ⟨_, prep⟩ := pre
  obtain ⟨_, same⟩ := arg
  have save := same.pair (prep.comp call)
  let src := fun u : {u // ¬ C u} ↦ Value.pair (I u).input (.ipAnswer u.val.a)
  let F : Env {u // ¬ C u} := ⟨fun _ ↦ silent, D.N, src, D.pre, save.out.1, save.out.2⟩
  have post : Act F (fun u ↦ .ipAnswer (slackOut u.val)) := by
    have a : Act F src := Act.arg _ rfl
    apply Act.begin (E := F) (fun _ ↦ rfl) a a.fst.fst.snd.snd.snd.snd.snd pos
    have b : SP F src := Run.arg F
    have ans := AnswerProjection.restore (E := F) (n := fun u ↦ (I u).base.n)
      (r := fun u ↦ (I u).base.p) (a := fun u ↦ u.val.a) b.fst.fst.fst.snd.fst.len b.snd
    exact ans.congr fun u ↦ by rw [inequalitiesAndCoordinateBounds_aux_output, ite_eq_right u.2]
  obtain ⟨_, restore⟩ := post
  exact ⟨_, save.comp restore⟩

private theorem inequalitiesAndCoordinateBounds_aux_wrapper (p : ICode) :
    ∃ (q : ICode) (d e : ℕ), ∀ (I : Trial) (t : Cost) (a : Answer (I.base.n + I.base.p)),
      (I.base.n ≠ 0 → IExec p (slackIP I).input t (.ipAnswer a)) →
      ∃ v, IExec q I.input v (.ipAnswer (if I.base.n = 0 then emptyAns I else projAns a)) ∧
        v.calls = 0 ∧ v.time ≤ (I.size + t.time + 2)^d ∧
        v.bits ≤ (I.size + t.time + (I.input.width + t.bits) + 2)^e := by
  obtain ⟨q, c, hc, ht, e, hb⟩ := inequalitiesAndCoordinateBounds_aux_assemble p
  obtain ⟨d, hd⟩ := ht.bound
  refine ⟨q, d, e, fun I t a ha ↦ ?_⟩
  let u : SlackTrace p := ⟨I, t, a, ha⟩
  exact ⟨c u, hc u, (Seed.Integral.noCalls (hc u)).1, hd u, hb u _ le_rfl⟩

/-- The slack system has at most twice the original dimension sum. For the time
bound take both width parameters to be zero. -/
private theorem inequalitiesAndCoordinateBounds_aux_budget
    {x w t v r d e C : ℕ} (hx : 2 ≤ x) (hw : w ≤ x^r)
    (ht : t ≤ C * (2*x)^d) (hv : v ≤ C * (2*x+w)^e) :
    x + t + v ≤ (1 + C + C) * x^((r+3)*(d+e+1)) := by
  have xp : 0 < x := by omega
  have le : 2*x + w ≤ x^(r+3) := by
    have xb : x ≤ x^(r+1) := Nat.le_self_pow (by omega) _
    have wb : w ≤ x^(r+1) := hw.trans (Nat.pow_le_pow_right xp (Nat.le_succ r))
    have sq : 3 ≤ x^2 := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left hx _)
    rw [show r+3 = r+1+2 by omega, pow_add]
    exact le_trans (by omega : 2*x + w ≤ x^(r+1)*3) (Nat.mul_le_mul_left _ sq)
  have ex : x ≤ x^((r+3)*(d+e+1)) := Nat.le_self_pow (by positivity) _
  have bound (m : ℕ) (hm : m ≤ d+e+1) :
      C * (2*x+w)^m ≤ C * x^((r+3)*(d+e+1)) := by
    apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left le m)).trans
    rw [← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (Nat.mul_le_mul_left _ hm))
  rw [add_mul, add_mul, one_mul]
  have tt := ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_add_right (2*x) w) d))
  exact Nat.add_le_add (Nat.add_le_add ex (tt.trans (bound d (by omega))))
    (hv.trans (bound e (by omega)))

private theorem inequalitiesAndCoordinateBounds_aux_degrees {d e : ℕ → ℕ}
    (hd : Computable d) (he : Computable e) (r a : ℕ) :
    Computable (fun m ↦ ((r+3)*(d m+e m+1))*a) := by
  have add := Primrec₂.to_comp Primrec.nat_add
  have mul := Primrec₂.to_comp Primrec.nat_mul
  exact mul.comp (mul.comp (Computable.const (r+3))
    (add.comp (add.comp hd he) (Computable.const 1))) (Computable.const a)

/-- Corollary 5.4 (Inequalities and coordinate bounds).
The deterministic program of Theorem 1.1 extends by slack variables to integral TU
equations and inequalities with coordinate bounds. Both degrees are computable from |G|.
The coefficient may depend on the fixed group. -/
theorem inequalitiesAndCoordinateBounds :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ I : InequalityIP.Trial,
        (I.base.L.G ≃+ G) → TotallyUnimodular I.problem.A →
        Solves q (d I.base.L.m) (e I.base.L.m) I.size I.input I.problem.Correct C := by
  obtain ⟨p, d, e, hd, he, solve⟩ := tuOptimization
  obtain ⟨q, a, b, wrap⟩ := inequalitiesAndCoordinateBounds_aux_wrapper p
  obtain ⟨r, hr⟩ := inequalitiesAndCoordinateBounds_aux_width
  refine ⟨q, _, _, inequalitiesAndCoordinateBounds_aux_degrees hd he r a,
    inequalitiesAndCoordinateBounds_aux_degrees hd he r b, ?_⟩
  intro G inst fin
  obtain ⟨C, hC⟩ := solve G
  refine ⟨(1+C+C)^(a+b), ?_⟩
  intro I iso ht
  obtain ⟨t, _, hex, _, ht', hb', y, rfl, hy⟩ :=
    hC (slackIP I) iso (inequalitiesAndCoordinateBounds_aux_tu I ht)
  obtain ⟨v, hv, hcall, hvt, hvb⟩ := wrap I t y (fun _ ↦ hex)
  let s := I.size
  let w := I.input.width
  let m := I.base.L.m
  have sz : (slackIP I).size ≤ 2*s := by
    simp only [s, Trial.size, Center.Data.size, inequalitiesAndCoordinateBounds_aux_slack]
    omega
  have time : s + t.time + 2 ≤ (1+C+C) * (s+2)^((r+3)*(d m+e m+1)) := by
    have htime : t.time ≤ C * (2*(s+2))^(d m) :=
      ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h := inequalitiesAndCoordinateBounds_aux_budget (r := r) (w := 0) (v := 0)
      (e := e m) (by omega) (Nat.zero_le _) htime (Nat.zero_le _)
    rw [show s + t.time + 2 = s + 2 + t.time + 0 by omega]
    exact h
  have bits : s + t.time + (w + t.bits) + 2 ≤
      (1+C+C) * (s+w+2)^((r+3)*(d m+e m+1)) := by
    have htime : t.time ≤ C * (2*(s+w+2))^(d m) :=
      ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hbits : t.bits ≤ C * (2*(s+w+2) + (slackIP I).input.width)^(e m) :=
      hb'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h := inequalitiesAndCoordinateBounds_aux_budget (by omega) (hr I) htime hbits
    rw [show s + t.time + (w + t.bits) + 2 = s + w + 2 + t.time + t.bits by omega]
    exact h
  have hpos : 0 < 1+C+C := by omega
  refine ⟨v, _, hv, hcall, ?_, ?_, _, rfl, ?_⟩
  · apply hvt.trans
    apply (Nat.pow_le_pow_left time a).trans
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (Nat.le_add_right ..))
  · apply hvb.trans
    apply (Nat.pow_le_pow_left bits b).trans
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (Nat.le_add_left ..))
  split
  · exact inequalitiesAndCoordinateBounds_aux_emptyCorrect I ‹_›
  · exact inequalitiesAndCoordinateBounds_aux_correct I y hy

end

end GroupConstrainedIP

end GroupOptimization
