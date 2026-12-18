import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Reduce

noncomputable section
namespace GroupOptimization
namespace GroupConstrainedIP

open Polyhedra Matrix GroupSFM.Machine Center

open IP

/-- Corollary 2.4. Translate the bounds by the ordinary working optimum x₀ and intersect
with [−(m−1), m−1]. An infinite endpoint contributes only the radius constraint. -/
def displacementQuery (I : Center.Data) (x₀ : Vec ℤ I.n) (c : Fractions I.n) : Center.Data :=
  let R : ℤ := ↑(I.L.m - 1)
  let S : IP.System I.p I.n :=
    { T := I.sys.T
      b := 0
      lower := fun j ↦ some (max (-R) ((I.sys.lower j).elim (-R) fun l ↦ l - x₀ j))
      upper := fun j ↦ some (min R ((I.sys.upper j).elim R fun u ↦ u - x₀ j)) }
  ⟨I.p, I.n, { I.L with r := I.L.r - evaluate I.L.γ x₀ }, S, c⟩

/-- Corollary 2.4. Keep the finite objective or save an improving integral direction of
label zero and switch to feasibility. The flag is true when the cost is kept. -/
def WorkingOptimum (I : Center.Data) (keep : Bool) (x₀ r : Vec ℤ I.n) (c : Fractions I.n) :=
  I.sys.Contains x₀ ∧
  (∀ y, I.sys.Contains y → evaluate c.val x₀ ≤ evaluate c.val y) ∧
  if keep then
    c.val = I.c.val ∧ ∀ y, I.problem.Relaxed y → evaluate I.c.val x₀ ≤ I.c.val ⬝ᵥ y
  else
    c.val = 0 ∧ I.sys.Recession r ∧ evaluate I.L.γ r = 0 ∧ evaluate I.c.val r < 0

/-- Corollary 2.4. Add x₀ back to the returned displacement. The bounded query cannot
be unbounded. An infeasibility reply must give infeasibility for the original problem. -/
def LiftDisplacement (I : Center.Data) (keep : Bool) (x₀ r : Vec ℤ I.n) (c : Fractions I.n)
    (a result : Answer I.n) :=
  I.problem.Correct result ∧
  match a with
  | .infeasible => result = .infeasible
  | .optimal y =>
    result = (if keep then .optimal (x₀+y) else .unbounded (x₀+y) r) ∧
    (∀ x, I.problem.Feasible x → evaluate c.val (x₀+y) ≤ evaluate c.val x)
  | .unbounded _ _ => False

/-- Corollary 2.4. A false first bit reports an empty LP. Otherwise save the objective flag,
ordinary optimum and direction (ignored for finite cost) beside the translated query.
The clipped box retains a working optimum whenever the prescribed label is attainable.
The preparation and recovery runs pay for all saved data and the actual solver reply. -/
def TranslatedDisplacements (I : Center.Data) (post : ICode) (d e C : ℕ) (out : Value) :=
  (out = noResult ∧ (¬∃ x, I.problem.Relaxed x) ∧ I.problem.Correct .infeasible) ∨
  ∃ keep x₀ r c, WorkingOptimum I keep x₀ r c ∧
    let memory := Value.pair (.bit keep) (.pair (.integerVector x₀) (.integerVector r))
    let J := displacementQuery I x₀ c
    out = withResult (.pair memory J.input) ∧ J.problem.Centered ∧
    ((∃ y, J.problem.Feasible y) ↔ ∃ x, I.problem.Feasible x) ∧
    ((∃ x, I.problem.Feasible x) → ∃ y : Vec ℤ I.n,
      J.problem.Correct (.optimal y) ∧ I.problem.Feasible (x₀+y) ∧
      ∀ x, I.problem.Feasible x → evaluate c.val (x₀+y) ≤ evaluate c.val x) ∧
    ∀ a, J.problem.Correct a →
      let data := Value.pair I.input (.pair memory (.ipAnswer a))
      Solves post d e data.words data (LiftDisplacement I keep x₀ r c a) C

open Displacement Certificates

/-- The clipped translate contains a minimizer of the working cost. -/
private theorem boundedDisplacements_aux_optimum {G : Type} [AddCommGroup G] [Fintype G]
    {p n : ℕ} (P : Instance p n G) (ht : TotallyUnimodular P.T) {x : Vec ℤ n}
    (hx : P.Baseline x) (hf : ∃ v, P.Feasible v) :
    ∃ y, (P.center x).Correct (.optimal y) ∧ P.Correct (.optimal (x + y)) := by
  obtain ⟨v,hv,hb,_⟩ := proximityInTUSystem G p n P x ht hx.1 hx.2 hf
  have best : P.Correct (.optimal (x + (v - x))) := by rwa [add_sub_cancel]
  refine ⟨v - x, ⟨(P.center_feasible hx.1 _).mpr ⟨best.1, ?_⟩, ?_⟩, best⟩
  · intro i
    rw [Pi.sub_apply, ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hb i)
  intro d hd
  have le := best.2 _ ((P.center_feasible hx.1 d).mp hd).1
  have add (u) : evaluate P.c (x + u) = evaluate P.c x + evaluate P.c u :=
    map_add (Distance.label P.c) x u
  rw [add, add, add_le_add_iff_left] at le
  exact le

/-- The recovery program produces the stated lift of the actual reply. -/
private theorem boundedDisplacements_aux_lift (J : Restore) :
    LiftDisplacement J.I J.t J.x J.d (cost J.I.c J.t) J.a J.result := by
  refine ⟨recovery J.I J.tu J.ok J.a J.valid, ?_⟩
  have ha : ((work J.I J.t).center J.x).Correct J.a := J.valid
  obtain ⟨b,y,hy⟩ := J.shape
  unfold Restore.result
  rw [hy] at ha ⊢
  cases b
  · rfl
  exact ⟨rfl, ((work J.I J.t).lift_opt J.tu J.ok.2.1 (z := y) ha).2⟩

private theorem boundedDisplacements_aux_post :
    ∃ (q : ICode) (d b : ℕ), ∀ J : Restore,
      Solves q d b J.src.words J.src
        (LiftDisplacement J.I J.t J.x J.d (cost J.I.c J.t) J.a) := by
  exact Act.finish (N := fun J : Restore ↦ J.src.words) (src := Restore.src)
    (h := Restore.words) (accept := fun J z ↦ ∃ a, z = .ipAnswer a ∧
      LiftDisplacement J.I J.t J.x J.d (cost J.I.c J.t) J.a a)
    Restore.assembled (fun J ↦ ⟨J.result, rfl, boundedDisplacements_aux_lift J⟩)

private theorem boundedDisplacements_aux_runs {q : ICode} {d b d' b' n : ℕ}
    {z : Value} {P : Value → Prop} (h : Runs q d b n z P) (hd : d ≤ d') (hb : b ≤ b') :
    Runs q d' b' n z P := by
  obtain ⟨t,w,he,hc,ht,hw,hp⟩ := h
  exact ⟨t,w,he,hc,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)),hp⟩

/-- Detecting an empty relaxation also covers systems with no columns. -/
private theorem boundedDisplacements_aux_empty {s : LPSolver} (ok : LPCorrect s)
    (i : domain) (he : deliver s i = .bit false) : ¬ ∃ y, i.val.problem.Relaxed y := by
  rintro ⟨y,hy⟩
  unfold deliver at he
  split at he
  next hn =>
    have ey : y = 0 := funext fun j ↦ by have := j.isLt; omega
    have hb := hy.1
    rw [ey, mulVec_zero] at hb
    have hz : ∀ j, i.val.sys.b j = 0 :=
      fun j ↦ Int.cast_eq_zero (α := ℚ) |>.mp (congrFun hb.symm j)
    rw [trivialQuery, ite_eq_left hz] at he
    contradiction
  rcases validRaw ok i.val with ⟨v,_,hv⟩ | ⟨v,d,e,_⟩ | ⟨v,d,e,_⟩
  · exact noPoint hv ⟨y, (relaxed _).mpr hy⟩
  · rw [e] at he
    cases he
  rw [e] at he
  cases he

/-- In the finite case the integral baseline attains the relaxation value. -/
private theorem boundedDisplacements_aux_working {s : LPSolver} (ok : LPCorrect s)
    (i : domain) {t : Bool} {x d : Vec ℤ i.val.n}
    (he : deliver s i = query i.val t x d) (h : ready i.val t x d) :
    WorkingOptimum i.val t x d (cost i.val.c t) := by
  refine ⟨h.2.1.1,h.2.1.2,?_⟩
  cases t
  · exact ⟨cost_no _, h.2.2 rfl⟩
  refine ⟨rfl, fun y hy ↦ ?_⟩
  unfold deliver at he
  split at he
  next hn =>
    rw [evaluate_eq_dot]
    exact le_of_eq (congrArg (i.val.c.val ⬝ᵥ ·) (funext fun j ↦ by have := j.isLt; omega))
  have lp := validRaw ok i.val
  rw [opposite_val] at lp
  rcases lp with ⟨v,e,_⟩ | ⟨v,w,e,_⟩ | ⟨v,w,e,hv,hw,hw',hc,_⟩
  · rw [e] at he
    cases he
  · rw [e] at he
    cases he
  -- The vertex returned after restricting signs is integral even with free variables.
  have eq := integralReply (w := i.val.c) (b := i.val.sys.b) (l := i.val.sys.lower)
    (u := i.val.sys.upper) (t := true) (y := .fractions w) ok i.property (v := v) e
  have hx := (intFeasible i.val _).mp (by rw [eq]; exact (relaxed _).mp hv)
  refine (h.2.1.2 _ hx).trans ?_
  change evaluate i.val.c.val (point i.val.n (.fractions v)) ≤ _
  rw [evaluate_eq_dot]
  change i.val.c.val ⬝ᵥ intVec ℚ (point i.val.n (.fractions v)) ≤ _
  rw [eq, ← neg_le_neg_iff, ← neg_dotProduct, ← neg_dotProduct, hc, ← hw',
    mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (intVec ℚ _)]
  exact dotProduct_le_dotProduct_of_nonneg_left ((relaxed _).mpr hy) hw

private def boundedDisplacements_aux_tag : Value → Value
  | .pair u v => withResult (.pair u v)
  | _ => noResult

/-- A successful preparation stores exactly the translation used by the query. -/
private theorem boundedDisplacements_aux_accept {s : LPSolver} (ok : LPCorrect s)
    {post : ICode} {d b : ℕ}
    (finish : ∀ J : Restore, Solves post d b J.src.words J.src
      (LiftDisplacement J.I J.t J.x J.d (cost J.I.c J.t) J.a))
    (i : domain) :
    TranslatedDisplacements i.val post d b 1 (boundedDisplacements_aux_tag (deliver s i)) := by
  have hs : success i.val (deliver s i) := by
    unfold deliver
    split
    · exact short _ (by assumption)
    exact successful ok _ i.property
  rcases hs with ⟨he,hf⟩ | ⟨t,x,r,he,h⟩
  · exact .inl ⟨by rw [he]; rfl, boundedDisplacements_aux_empty ok i he, hf⟩
  refine .inr ⟨t,x,r,cost i.val.c t,boundedDisplacements_aux_working ok i he h,?_⟩
  have hm : Fintype.card i.val.L.G = i.val.L.m :=
    (Fintype.card_congr i.val.L.e.symm).trans (Fintype.card_fin _)
  have hr : (↑(i.val.L.m - 1) : ℤ) = Instance.radius i.val.L.G := by
    rw [Instance.radius, hm]
  unfold displacementQuery
  rw [hr, he]
  let P := work i.val t
  have best := boundedDisplacements_aux_optimum P i.property h.2.1
  refine ⟨rfl, P.center_centered h.2.1, ⟨?_,?_⟩, ?_, ?_⟩
  · rintro ⟨y,hy⟩
    exact ⟨x + y, ((P.center_feasible h.2.1.1 y).mp hy).1⟩
  · intro hf
    obtain ⟨y,hy,_⟩ := best hf
    exact ⟨y,hy.1⟩
  · intro hf
    obtain ⟨y,hy,hv⟩ := best hf
    exact ⟨y,hy,hv.1,hv.2⟩
  intro a ha
  exact finish ⟨i.val,t,x,r,a,i.property,h,ha⟩

/-- In dimension zero the test uses only the addition table and the right-hand side. -/
private theorem boundedDisplacements_aux_zero :
    Act Displacement.env (fun i ↦ boundedDisplacements_aux_tag (trivialQuery i.val)) := by
  have a : Seed.SP Displacement.env src := Seed.Run.arg _
  have b := a.snd.snd.fst
  have flag : Seed.SP Displacement.env (fun i ↦ .bit (decide (∀ j, i.val.sys.b j = 0))) := by
    refine b.len.all (R := fun i j ↦ i.val.sys.b j = 0) fun D l hj ↦ ?_
    have t := (b.pull l).get (i := fun i ↦ i.2) hj
    exact (t.eqQ (t.subQ t)).iff fun _ ↦ by simp
  have tagged : Seed.SP Displacement.env
      (fun i ↦ boundedDisplacements_aux_tag (trivialQuery i.val)) := by
    have x := a.snd.snd.snd.snd.snd.fst
    have yes := Seed.Run.yes Displacement.env
    have no := Seed.Run.no Displacement.env
    have payload := (yes.both (x.both x)).both a
    refine (flag.ite (yes.both payload) (no.both no)).congr fun i ↦ ?_
    unfold trivialQuery
    split <;> rfl
  have arg : Act Displacement.env src := Act.arg _ rfl
  obtain ⟨_,tab⟩ := arg.fst.fst
  obtain ⟨_,same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ (i.val.L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) tagged
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

/-- Run the certificate program of Lemma 2.1 once and retain its feasibility bit. -/
private theorem boundedDisplacements_aux_issue {Ω : Type 1} {E : Env Ω} {I : Ω → Data}
    {s : LPSolver} (ok : LPCorrect s) (prog : LPProgram.{1} s)
    (tu : ∀ i, TotallyUnimodular (I i).sys.T) (h : SP E (fun i ↦ (I i).input))
    (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ boundedDisplacements_aux_tag (issue (I i) (raw s (I i)))) := by
  choose a t x y e using fun i ↦ shape (validRaw ok (I i))
  refine (((rawCode ok prog h).congr e).integer hs).share hs fun F l hz ↦ ?_
  have hf := l.silent hs
  apply (hz.fst.fst.holds.integer hf).branch
  · have k := F.on_lift (fun i ↦ a i = true)
    have yes := successCode (E := F.on (fun i ↦ a i = true)) (I := fun i ↦ I i.val)
      (X := fun i ↦ x i.val) (Y := fun i ↦ y i.val) (t := fun i ↦ t i.val)
      ok (fun i ↦ tu i.val) ((h.pull l).pull k) (hz.fst.snd.pull k)
      (hz.snd.fst.pull k) (hz.snd.snd.pull k) (fun i ↦ by rw [e,i.2]; rfl) (k.silent hf)
    exact (((Run.yes _).integer (k.silent hf)).pair yes).congr fun i ↦ by rw [e,i.2]; rfl
  have k := F.on_lift (fun i ↦ ¬ a i = true)
  have no := (Run.no _).integer (k.silent hf)
  exact (no.pair no).congr fun i ↦ by rw [e,Bool.eq_false_iff.mpr i.2]; rfl

private theorem boundedDisplacements_aux_pre {s : LPSolver} (ok : LPCorrect s)
    (prog : LPProgram.{1} s) :
    Act Displacement.env (fun i ↦ boundedDisplacements_aux_tag (deliver s i)) := by
  have a : Act Displacement.env src := Act.arg _ rfl
  apply a.snd.snd.snd.snd.snd.fst.len.byZero
  · obtain ⟨q,t,he,ht,hb⟩ := boundedDisplacements_aux_zero
    let f := fun i : {i : domain // i.val.n = 0} ↦ i.val
    refine ⟨q,t ∘ f,fun i ↦ ?_,ht.pull f,hb.pull f⟩
    simp only [deliver,i.2,ite_true]
    exact he i.val
  let D := Displacement.env.on (fun i ↦ ¬ i.val.n = 0)
  have arg : Act D (fun i ↦ src i.val) := Act.arg _ rfl
  have eq (i : {i : domain // ¬ i.val.n = 0}) :
      deliver s i.1 = issue i.1.val (raw s i.1.val) := ite_eq_right i.2
  simp only [eq]
  exact Act.beginInteger (E := D) arg arg.snd.snd.snd.snd.snd (fun i ↦ Nat.pos_of_ne_zero i.2)
    (boundedDisplacements_aux_issue (E := D) (I := fun i ↦ i.val.val)
      ok prog (fun i ↦ i.val.property) (Run.arg D) (fun _ ↦ rfl))

/-- Corollary 2.4 (Reduction to bounded displacements). Compute the actual translated
instance in strongly polynomial time. Preserve feasibility and lift every correct answer,
including the saved direction when the original LP is unbounded. Both stages use
degrees computable from the group order and a common coefficient C for each G. -/
theorem boundedDisplacements :
    ∃ (pre post : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ I : Center.Data, (I.L.G ≃+ G) → TotallyUnimodular I.sys.T →
        let d := time I.L.m
        let b := bits I.L.m
        Runs pre d b I.size I.input (TranslatedDisplacements I post d b C) C := by
  obtain ⟨s,ok,prog⟩ :=
    lpProgram.{1} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨post,d,b,hpost⟩ := boundedDisplacements_aux_post
  obtain ⟨pre,c,e,hpre⟩ := Act.finish (N := Displacement.N) (src := src) (h := Displacement.words)
    (accept := fun i z ↦ z = boundedDisplacements_aux_tag (deliver s i))
    (boundedDisplacements_aux_pre ok prog) (fun _ ↦ rfl)
  refine ⟨pre,post,fun _ ↦ max c d,fun _ ↦ max e b,.const _,.const _,fun _ _ _ ↦ ⟨1,?_⟩⟩
  intro I _ ht
  let i : domain := ⟨I,ht⟩
  obtain ⟨t,z,he,hc,htime,hbits,rfl⟩ := boundedDisplacements_aux_runs (hpre i)
    (le_max_left c d) (le_max_left e b)
  refine ⟨t,_,he,hc,htime,hbits,boundedDisplacements_aux_accept ok (fun J ↦ ?_) i⟩
  exact boundedDisplacements_aux_runs (hpost J) (le_max_right c d) (le_max_right e b)

end GroupConstrainedIP

end GroupOptimization
