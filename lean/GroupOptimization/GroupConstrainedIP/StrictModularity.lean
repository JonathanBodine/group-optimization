import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import GroupOptimization.GroupConstrainedIP.InequalitiesAndCoordinateBounds
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity

/-!
# Theorem 1.4. Strictly Δ-modular integer programming
-/

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra

variable {p n : ℕ}

/-- Theorem 1.4 requires full column rank and magnitude Δ for every nonzero maximal minor. Repeated
row indices give determinant zero. -/
def Strict (A : Mat ℤ p n) (Δ : ℕ) : Prop :=
  (overQ A).rank = n ∧
  ∀ I : Fin n → Fin p, (A.submatrix I id).det ≠ 0 →
    (A.submatrix I id).det.natAbs = Δ

end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

open Matrix GroupSFM Certificates
open scoped Classical

private structure strictModularity_aux_Data (Δ : ℕ) where
  I : StrictIP.Data
  h : Strict I.A Δ

local notation "Datum" => strictModularity_aux_Data
variable {Δ : ℕ}

private def strictModularity_aux_rows (u : Datum Δ) :=
  Greedy.order (overQ u.I.A) ∅ u.h.1

local notation "rowsOf" => strictModularity_aux_rows

private def strictModularity_aux_basis (u : Datum Δ) := u.I.A.submatrix (rowsOf u) id

local notation "basisOf" => strictModularity_aux_basis

private theorem strictModularity_aux_nonsingular (u : Datum Δ) : (basisOf u).det ≠ 0 := by
  have hl : LinearIndependent ℚ (overQ (basisOf u)).row :=
    (Greedy.order_spec (overQ u.I.A) ∅ u.h.1).2
  have hd := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl))
  simpa [overQ, ← Int.cast_det] using hd

private theorem strictModularity_aux_det (u : Datum Δ) : (basisOf u).det.natAbs = Δ :=
  u.h.2 _ (strictModularity_aux_nonsingular u)

private def strictModularity_aux_inverse (u : Datum Δ) :=
  Lattice.Inverse.ofDet (strictModularity_aux_nonsingular u)

local notation "invOf" => strictModularity_aux_inverse

private def strictModularity_aux_normal (u : Datum Δ) : Mat ℤ u.I.p u.I.n :=
  fun i j ↦ (u.I.A * (invOf u).num) i j / ((invOf u).den : ℤ)

local notation "normalOf" => strictModularity_aux_normal

/-- Cramer's rule makes each division in the change of coordinates exact. -/
private theorem strictModularity_aux_scaled (u : Datum Δ) :
    ((invOf u).den : ℤ) • normalOf u = u.I.A * (invOf u).num := by
  ext i j
  apply Int.mul_ediv_cancel'
  change ((basisOf u).det.natAbs : ℤ) ∣ Affine.numerator u.I.A (rowsOf u) i j
  rw [Affine.entry_minor, strictModularity_aux_det]
  apply dvd_mul_of_dvd_right
  let J := Function.update (rowsOf u) j i
  change (Δ : ℤ) ∣ (u.I.A.submatrix J id).det
  by_cases hz : (u.I.A.submatrix J id).det = 0
  · rw [hz]; exact dvd_zero _
  rcases Int.natAbs_eq_iff.mp (u.h.2 J hz) with h | h <;> simp [h]

private theorem strictModularity_aux_reconstruct (u : Datum Δ) :
    normalOf u * basisOf u = u.I.A := by
  have he : ((invOf u).den : ℤ) • (normalOf u * basisOf u) =
      ((invOf u).den : ℤ) • u.I.A := by
    rw [← Matrix.smul_mul, strictModularity_aux_scaled, Matrix.mul_assoc,
      (invOf u).num_eq, Lattice.numerator_mul, Matrix.mul_smul, Matrix.mul_one, (invOf u).den_eq]
  ext i j
  have hd : ((invOf u).den : ℤ) ≠ 0 := by exact_mod_cast (invOf u).pos.ne'
  exact mul_left_cancel₀ hd (congrFun (congrFun he i) j)

private theorem strictModularity_aux_normalQ (u : Datum Δ) :
    overQ (normalOf u) = overQ u.I.A * (overQ (basisOf u))⁻¹ := by
  have e := castMM (normalOf u) (basisOf u)
  rw [strictModularity_aux_reconstruct] at e
  rw [e, Matrix.mul_assoc, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (invOf u).rational_ne), Matrix.mul_one]

/-- Complementary identity rows extend a minor to a maximal one. -/
private theorem strictModularity_aux_tu (u : Datum Δ) : TotallyUnimodular (normalOf u) := by
  have sub (J : Fin u.I.n → Fin u.I.p) :
      (normalOf u).submatrix J id * basisOf u = u.I.A.submatrix J id := by
    have h := congrArg (fun M : Mat ℤ u.I.p u.I.n ↦ M.submatrix J id)
      (strictModularity_aux_reconstruct u)
    rwa [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at h
  have hd := strictModularity_aux_nonsingular u
  have unit : (normalOf u).submatrix (rowsOf u) id = 1 := by
    have he := congrArg (fun M ↦ M * (basisOf u).adjugate) (sub (rowsOf u))
    change _ * basisOf u * (basisOf u).adjugate = basisOf u * (basisOf u).adjugate at he
    rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at he
    ext i j
    exact mul_left_cancel₀ hd (congrFun (congrFun he i) j)
  intro k f g _ hg
  obtain ⟨J,hJ⟩ := Affine.complete_minor unit f g hg
  rw [← hJ]
  have eq := congrArg Matrix.det (sub J)
  rw [det_mul] at eq
  by_cases hz : (u.I.A.submatrix J id).det = 0
  · refine ⟨0, ?_⟩
    rw [SignType.coe_zero]
    exact ((mul_eq_zero.mp (eq.trans hz)).resolve_right hd).symm
  have same := (u.h.2 J hz).trans (strictModularity_aux_det u).symm
  rcases Int.natAbs_eq_natAbs_iff.mp same with he | he
  · exact ⟨1, (mul_right_cancel₀ hd ((eq.trans he).trans (one_mul _).symm)).symm⟩
  · refine ⟨-1, ?_⟩
    simpa using (mul_right_cancel₀ hd ((eq.trans he).trans (neg_one_mul _).symm)).symm

private def strictModularity_aux_price (u : Datum Δ) : Fractions u.I.n where
  num := clearVec u.I.c ᵥ* (invOf u).num
  den := fun _ ↦ factor u.I.c * (invOf u).den
  pos := fun _ ↦ Nat.mul_pos (positive _) (invOf u).pos

local notation "priceOf" => strictModularity_aux_price

private theorem strictModularity_aux_cost (u : Datum Δ) (x : Vec ℤ u.I.n) :
    evaluate (priceOf u).val (basisOf u *ᵥ x) = evaluate u.I.c.val x := by
  let D := invOf u
  have hp := (posQ u.I.c).ne'
  have hd : (D.den : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have eq : (priceOf u).val = (D.den : ℚ)⁻¹ • (u.I.c.val ᵥ* overQ D.num) := by
    funext j
    change ((clearVec u.I.c ᵥ* D.num) j : ℚ) / ((factor u.I.c * D.den : ℕ) : ℚ) = _
    have he : ((clearVec u.I.c ᵥ* D.num) j : ℚ) =
        (intVec ℚ (clearVec u.I.c) ᵥ* overQ D.num) j :=
      (Int.castRingHom ℚ).map_vecMul D.num _ j
    rw [he, cleared, smul_vecMul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
      ← div_div, mul_div_cancel_left₀ _ hp, div_eq_inv_mul]
    rfl
  rw [eq, evaluate_eq_dot, evaluate_eq_dot]
  change _ ⬝ᵥ intVec ℚ (basisOf u *ᵥ x) = _ ⬝ᵥ intVec ℚ x
  rw [smul_dotProduct, ← dotProduct_mulVec, ← castVec, mulVec_mulVec,
    D.num_eq, Lattice.numerator_mul, ← D.den_eq, smul_mulVec, one_mulVec]
  have cast : intVec ℚ ((D.den : ℤ) • x) = (D.den : ℚ) • intVec ℚ x := by
    ext; simp [intVec]
  rw [cast, dotProduct_smul, inv_smul_smul₀ hd]

private def strictModularity_aux_trial (u : Datum Δ) (H : Labelling.{0} u.I.n) :
    InequalityIP.Trial :=
  ⟨⟨u.I.p, u.I.n, H, ⟨normalOf u, u.I.b, fun _ ↦ none, fun _ ↦ none⟩, priceOf u⟩,
    fun _ ↦ false⟩

local notation "trialOf" => strictModularity_aux_trial

private def strictModularity_aux_decode (u : Datum Δ) : Answer u.I.n → Answer u.I.n
  | .infeasible => .infeasible
  | .optimal z => .optimal ((invOf u).solve z)
  | .unbounded z d => .unbounded ((invOf u).solve z) ((invOf u).solve d)

local notation "decodeBy" => strictModularity_aux_decode

private theorem strictModularity_aux_correct (u : Datum Δ) (H : Labelling.{0} u.I.n)
    (hH : QuotientLabelling u.I.L (basisOf u) H) (a : Answer u.I.n)
    (ha : (trialOf u H).problem.Correct a) : u.I.problem.Correct (decodeBy u a) := by
  have lift (x) (hx : u.I.problem.Feasible x) :
      (trialOf u H).problem.Feasible (basisOf u *ᵥ x) := by
    refine ⟨?_, fun _ h ↦ Bool.noConfusion h, by simp [Within, strictModularity_aux_trial,
      InequalityIP.Trial.problem], (hH.2.2.2 _).mpr ⟨x, rfl, hx.2.2.2⟩⟩
    change normalOf u *ᵥ basisOf u *ᵥ x ≤ u.I.b
    rw [mulVec_mulVec, strictModularity_aux_reconstruct]
    exact hx.1
  have down (z) (hz : (trialOf u H).problem.Feasible z) :
      ∃ x, basisOf u *ᵥ x = z ∧ u.I.problem.Feasible x := by
    obtain ⟨x, rfl, hx⟩ := (hH.2.2.2 z).mp hz.2.2.2
    refine ⟨x, rfl, ?_, fun _ h ↦ Bool.noConfusion h, by simp [Within, StrictIP.Data.problem,
      Inequalities.plain], hx⟩
    have h : normalOf u *ᵥ basisOf u *ᵥ x ≤ u.I.b := hz.1
    rwa [mulVec_mulVec, strictModularity_aux_reconstruct] at h
  cases a with
  | infeasible => exact fun x hx ↦ ha _ (lift x hx)
  | optimal z =>
    obtain ⟨x, rfl, hx⟩ := down z ha.1
    rw [strictModularity_aux_decode, Lattice.Inverse.solve_mul]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h : evaluate (priceOf u).val (basisOf u *ᵥ x) ≤
        evaluate (priceOf u).val (basisOf u *ᵥ y) := ha.2 _ (lift y hy)
    rwa [strictModularity_aux_cost, strictModularity_aux_cost] at h
  | unbounded z d =>
    obtain ⟨x, rfl, hx⟩ := down z ha.1
    obtain ⟨v, rfl, hv⟩ := (hH.2.2.1 d).mp ha.2.1.2.2.2
    rw [strictModularity_aux_decode, Lattice.Inverse.solve_mul, Lattice.Inverse.solve_mul]
    refine ⟨hx, ⟨?_, fun _ h ↦ Bool.noConfusion h, by simp [Recedes, StrictIP.Data.problem,
      Inequalities.plain], hv⟩, (strictModularity_aux_cost u v).symm.trans_lt ha.2.2⟩
    have h : normalOf u *ᵥ basisOf u *ᵥ v ≤ 0 := ha.2.1.1
    rwa [mulVec_mulVec, strictModularity_aux_reconstruct] at h

private def strictModularity_aux_request (u : Datum Δ) : Value :=
  .pair u.I.L.input (.integerMatrix (basisOf u))

local notation "requestOf" => strictModularity_aux_request

section
variable {Ω : Type*} {E : Env Ω} {U : Ω → Datum Δ}

private theorem strictModularity_aux_select (h : SP E (fun i ↦ (U i).I.input)) :
    SP E (fun i ↦ requestOf (U i)) := by
  have m : SP E (fun i ↦ .mat (overQ (U i).I.A)) := h.snd.fst
  have r := m.greedyOrder m.len.empty (fun i ↦ (U i).h.1)
  exact h.fst.both (m.pickRows r)

private theorem strictModularity_aux_prices
    (hc : SP E (fun i ↦ .fractions (U i).I.c))
    (hd : SP E (fun i ↦ .inverseZ (invOf (U i)))) :
    SP E (fun i ↦ .fractions (priceOf (U i))) := by
  have num : SP E (fun i ↦ .integerVector (priceOf (U i)).num) := by
    refine hd.snd.len.vector fun D l hj ↦ ?_
    exact (((clearProgram hc).pull l).dot ((hd.snd.pull l).matrixColumn hj)).congr fun j ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_vecMul (invOf (U j.1)).num
        (clearVec (U j.1).I.c) j.2).symm
  have den := (factors hc).mulQ hd.fst
  exact num.both (num.len.vector fun _ l _ ↦
    (den.pull l).congr fun _ ↦ by simp [strictModularity_aux_price])

private theorem strictModularity_aux_setup {H : ∀ i, Labelling.{0} (U i).I.n}
    (h : SP E (fun i ↦ (U i).I.input)) (hl : SP E (fun i ↦ (H i).input)) :
    SP E (fun i ↦ (trialOf (U i) (H i)).input) := by
  have a : SP E (fun i ↦ .mat (overQ (U i).I.A)) := h.snd.fst
  have b : SP E (fun i ↦ .mat (overQ (basisOf (U i)))) :=
    (strictModularity_aux_select (U := U) h).snd
  have inv := b.invertQ (fun i ↦ (invOf (U i)).rational_ne)
  have mat : SP E (fun i ↦ .integerMatrix (normalOf (U i))) :=
    (a.matrixMul inv b.len).congr fun i ↦ congrArg Value.mat (strictModularity_aux_normalQ _).symm
  have c := strictModularity_aux_prices (U := U) h.snd.snd.snd
    (b.integerInverse (fun i ↦ invOf (U i)))
  have ends : SP E (fun i ↦ .ends (fun _ : Fin (U i).I.n ↦ none)) :=
    b.len.vec fun D _ _ ↦ ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  have flags := a.len.vec (x := fun _ _ ↦ .bit false) fun D _ _ ↦ Run.no D
  exact (hl.both (mat.both (h.snd.snd.fst.both (ends.both (ends.both c))))).both flags

end

/-- Read the two answer tags before applying the inverse to each supplied vector. -/
private theorem strictModularity_aux_restore {Ω : Type*} {E : Env Ω}
    {U : Ω → Datum Δ} {a : ∀ i, Answer (U i).I.n} (hs : ∀ i, E.oracle i = silent)
    (hi : SP E (fun i ↦ (U i).I.input)) (ha : SP E (fun i ↦ .ipAnswer (a i))) :
    ISP E (fun i ↦ .ipAnswer (decodeBy (U i) (a i))) := by
  have bmat : SP E (fun i ↦ .mat (overQ (basisOf (U i)))) :=
    (strictModularity_aux_select (U := U) hi).snd
  have hd := bmat.integerInverse (fun i ↦ invOf (U i))
  have shape (i) : ∃ (b c : Bool) (y z : Vec ℤ (U i).I.n),
      a i = if b then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases a i with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose b c y z e using shape
  let payload := fun i ↦ if c i then (Value.integerVector (y i)).pair (.integerVector (z i))
    else Value.integerVector (y i)
  have reply : SP E (fun i ↦ .pair (.bit (b i))
      (if b i then .pair (.bit (c i)) (payload i) else .bit false)) :=
    ha.congr fun i ↦ by rw [e]; unfold payload; cases b i <;> cases c i <;> rfl
  apply (reply.fst.holds.integer hs).branch
  · let l := E.on_lift (fun i ↦ b i = true)
    let F := E.on (fun i ↦ b i = true)
    have ok : SP F (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply (ok.fst.holds.integer (l.silent hs)).branch
    · let k := F.on_lift (fun i ↦ c i.1 = true)
      let D := F.on (fun i ↦ c i.1 = true)
      have pair : SP D (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull k).congr fun i ↦ ite_eq_left i.2
      have sh := (k.trans l).silent hs
      have d := hd.pull (k.trans l)
      have x := d.latticeSolve (x := fun i ↦ y i.1.1) pair.fst sh
      have v := d.latticeSolve (x := fun i ↦ z i.1.1) pair.snd sh
      have yes := (Run.yes D).integer sh
      exact (yes.pair (yes.pair (x.pair v))).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    · let k := F.on_lift (fun i ↦ ¬ c i.1 = true)
      let D := F.on (fun i ↦ ¬ c i.1 = true)
      have point : SP D (fun i ↦ .integerVector (y i.val.val)) :=
        (ok.snd.pull k).congr fun i ↦ ite_eq_right i.2
      have sh := (k.trans l).silent hs
      have x := (hd.pull (k.trans l)).latticeSolve (x := fun i ↦ y i.1.1) point sh
      exact (((Run.yes D).integer sh).pair (((Run.no D).integer sh).pair x)).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  · let D := E.on (fun i ↦ ¬ b i = true)
    exact (((Run.no D).both (Run.no D)).integer (fun i ↦ hs i.1)).congr fun i ↦ by
      rw [e, ite_eq_right i.2]; rfl

/-- In dimension zero the empty numerator array is the only candidate. -/
private def strictModularity_aux_empty (I : StrictIP.Data) : Answer I.n :=
  if (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ ∀ j, 0 ≤ I.b j
  then .optimal I.c.num else .infeasible

local notation "emptyAnswer" => strictModularity_aux_empty

private theorem strictModularity_aux_emptyCorrect (I : StrictIP.Data) (h : I.n = 0) :
    I.problem.Correct (emptyAnswer I) := by
  have unique (x y : Vec ℤ I.n) : x = y := funext fun j ↦ by have := j.isLt; omega
  have iff (x : Vec ℤ I.n) : I.problem.Feasible x ↔
      (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ ∀ j, 0 ≤ I.b j := by
    rw [unique x 0]
    simp [StrictIP.Data.problem, Inequalities.plain, Inequalities.Feasible, Within,
      evaluate, Pi.le_def, ← Fin.ext_iff, and_comm]
  unfold strictModularity_aux_empty
  split
  · rename_i ok
    exact ⟨(iff _).mpr ok, fun y _ ↦ by rw [unique y I.c.num]⟩
  rename_i hn
  exact fun x hx ↦ hn ((iff x).mp hx)

private theorem strictModularity_aux_emptyProgram {Ω : Type*} {E : Env Ω} {I : Ω → StrictIP.Data}
    (hs : ∀ u, E.oracle u = silent) (he : E.src = fun u ↦ (I u).input) :
    Act E (fun u ↦ .ipAnswer (emptyAnswer (I u))) := by
  have arg : Act E (fun u ↦ (I u).input) := Act.arg E he
  have h : Seed.SP E (fun u ↦ (I u).input) := (Seed.Run.arg E).congr (congrFun he)
  have group := (Seed.labellingGroup (L := fun u ↦ (I u).L) h.fst).fst.eq h.fst.snd.snd
  have b := h.snd.snd.fst
  have rhs : Seed.SP E (fun u ↦ .bit (decide (∀ i, 0 ≤ (I u).b i))) := by
    refine b.len.all (R := fun u i ↦ 0 ≤ (I u).b i) fun _ r hi ↦ ?_
    have t := (b.pull r).get (i := fun i ↦ i.2) hi
    exact ((t.subQ t).leQ t).iff fun _ ↦ by simp
  have yes := (Seed.Run.yes E).both ((Seed.Run.no E).both h.snd.snd.snd.fst)
  have no := (Seed.Run.no E).both (Seed.Run.no E)
  have out : Seed.SP E (fun u ↦ .ipAnswer (emptyAnswer (I u))) := by
    refine ((group.conj rhs).ite yes no).congr fun u ↦ ?_
    unfold strictModularity_aux_empty
    split <;> rfl
  obtain ⟨_, tab⟩ := arg.fst.fst
  obtain ⟨_, same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  obtain ⟨_, run⟩ := Seed.Integral.discrete hs out
  rw [he] at run
  exact ⟨_, ((init.comp init.out.first).pair same).comp run⟩

/-- Record the two calls and their costs. The second call is only made after
the quotient construction succeeds. The cost fields are used solely for bounds. -/
private structure strictModularity_aux_Trace (Δ : ℕ) (q p : ICode) where
  u : Datum Δ
  ok : Bool
  H : Labelling.{0} u.I.n
  s : Cost
  t : Cost
  a : Answer u.I.n
  quotient : IExec q (requestOf u) s (.pair (.bit ok) (if ok then H.input else .bit false))
  optimize : ok → IExec p (trialOf u H).input t (.ipAnswer a)

local notation "RecordOf" => strictModularity_aux_Trace
variable {q p : ICode}

private def strictModularity_aux_env (Δ : ℕ) (q p : ICode) : Env (RecordOf Δ q p) where
  oracle := fun _ ↦ silent
  N := fun v ↦ v.u.I.size + v.s.time + v.t.time
  pre := fun v B ↦ v.u.I.input.width + v.s.bits + v.t.bits ≤ B
  src := fun v ↦ v.u.I.input
  words := by
    obtain ⟨d, hd⟩ := Rows.words.bound
    exact ⟨d, fun v _ _ ↦ (hd v.u.I).trans (Nat.pow_le_pow_left (by dsimp; omega) _)⟩
  width := Small.budget fun _ _ h ↦ by omega

private def strictModularity_aux_answer (v : RecordOf Δ q p) : Answer v.u.I.n :=
  if v.u.I.n = 0 then emptyAnswer v.u.I
  else if v.ok then decodeBy v.u v.a else .infeasible

local notation "envOf" => strictModularity_aux_env
local notation "resultOf" => strictModularity_aux_answer

/-- Combine the original data with the result of a subroutine. -/
private theorem strictModularity_aux_save {Ω : Type*} {E : Env Ω} {x y : Ω → Value}
    (src : Act E E.src) (h : Act E x)
    (body : ∀ F : Env Ω, F.oracle = E.oracle → F.N = E.N → F.pre = E.pre →
      F.src = (fun i ↦ .pair (E.src i) (x i)) → Act F y) : Act E y := by
  obtain ⟨_, same⟩ := src
  obtain ⟨_, run⟩ := h
  have save := same.pair run
  let F : Env Ω := ⟨E.oracle, E.N, _, E.pre, save.out.1, save.out.2⟩
  obtain ⟨_, next⟩ := body F rfl rfl rfl rfl
  exact ⟨_, save.comp next⟩

/-- Form the TU input, call Corollary 5.4 and recover the point and possible ray. -/
private theorem strictModularity_aux_accepted {Ω : Type*} {E : Env Ω}
    (v : Ω → RecordOf Δ q p) (hs : ∀ i, E.oracle i = silent)
    (he : E.src = fun i ↦ (v i).u.I.input.pair (withResult (v i).H.input))
    (hn : ∀ i, 0 < (v i).u.I.n) (ho : ∀ i, (v i).ok = true)
    (ht : Time E.N (fun i ↦ (v i).t.time)) (hw : Small E.N E.pre (fun i ↦ (v i).t.bits)) :
    Act E (fun i ↦ .ipAnswer (resultOf (v i))) := by
  have arg : Act E (fun i ↦ (v i).u.I.input.pair (withResult (v i).H.input)) := Act.arg _ he
  have self : Act E E.src := he.symm ▸ arg
  have call : Act E (fun i ↦ .ipAnswer (v i).a) := by
    have prep : Act E (fun i ↦ (trialOf (v i).u (v i).H).input) := by
      apply Act.begin hs self arg.fst.snd.snd.snd hn
      have b := (Run.arg E).congr (congrFun he)
      exact strictModularity_aux_setup (U := fun i ↦ (v i).u) (H := fun i ↦ (v i).H)
        b.fst b.snd.snd
    obtain ⟨_, setup⟩ := prep
    have run : Seed.Integral.Runs E.N E.pre (fun i ↦ (trialOf (v i).u (v i).H).input)
        p (fun i ↦ .ipAnswer (v i).a) :=
      ⟨fun i ↦ (v i).t, fun i ↦ (v i).optimize (ho i), ht, hw⟩
    exact ⟨_, setup.comp run⟩
  refine strictModularity_aux_save self call fun F hF _ _ hf ↦ ?_
  rw [he] at hf
  have a := Act.arg F hf
  have same : Act F F.src := hf.symm ▸ a
  apply Act.beginInteger same a.fst.fst.snd.snd.snd hn
  have b := (Run.arg F).congr (congrFun hf)
  have silentF : ∀ i, F.oracle i = silent := hF.symm ▸ hs
  exact (strictModularity_aux_restore (U := fun i ↦ (v i).u) (a := fun i ↦ (v i).a)
    silentF b.fst.fst b.snd).congr fun i ↦ by
      rw [strictModularity_aux_answer, ite_eq_right (hn i).ne', ite_eq_left (ho i)]

private theorem strictModularity_aux_assemble (Δ : ℕ) (q p : ICode) :
    Act (envOf Δ q p) (fun v ↦ .ipAnswer (resultOf v)) := by
  let E := envOf Δ q p
  let C := fun v : RecordOf Δ q p ↦ v.u.I.n = 0
  have arg : Act E (fun v ↦ v.u.I.input) := Act.arg E rfl
  apply arg.snd.snd.snd.fst.len.byZero
  · have e (v : {v // C v}) : resultOf v.1 = emptyAnswer v.1.u.I := ite_eq_left v.2
    simp only [e]
    exact strictModularity_aux_emptyProgram (E := E.on C) (I := fun v ↦ v.val.u.I)
      (fun _ ↦ rfl) rfl
  let D := E.on (fun v ↦ ¬ C v)
  let U := fun v : {v // ¬ C v} ↦ v.val.u
  have pos (v) : 0 < (U v).I.n := Nat.pos_of_ne_zero v.property
  have orig : Act D (fun v ↦ (U v).I.input) := Act.arg _ rfl
  have prep : Act D (fun v ↦ requestOf (U v)) :=
    Act.begin (E := D) (fun _ ↦ rfl) orig orig.snd.snd.snd pos
      (strictModularity_aux_select (U := U) (Run.arg D))
  let out := fun v : {v // ¬ C v} ↦ Value.pair (.bit v.val.ok)
    (if v.val.ok then v.val.H.input else .bit false)
  have call : Act D out := by
    obtain ⟨_, setup⟩ := prep
    have run : Seed.Integral.Runs D.N D.pre (fun v ↦ requestOf (U v)) q out :=
      ⟨fun v ↦ v.val.s, fun v ↦ v.val.quotient,
       Small.base.mono fun v ↦ by
         change v.val.s.time ≤ v.val.u.I.size + v.val.s.time + v.val.t.time
         omega,
       Small.budget fun v B h ↦ by
         change v.val.u.I.input.width + v.val.s.bits + v.val.t.bits ≤ B at h
         change v.val.s.bits ≤ B
         omega⟩
    exact ⟨_, setup.comp run⟩
  refine strictModularity_aux_save (E := D) orig call fun F ho hN hP hf ↦ ?_
  have saved : Act F (fun v ↦ .pair (D.src v) (out v)) := Act.arg _ hf
  let ok := fun v : {v // ¬ C v} ↦ v.val.ok = true
  have flag : Act F (fun v ↦ .bit (decide (ok v))) := by
    simp only [ok, Bool.decide_eq_true]
    exact saved.snd.fst
  obtain ⟨_, test⟩ := flag
  refine Seed.Integral.split (E := F) (a := fun v ↦ .ipAnswer (resultOf v.val))
    (C := ok) test ?_ ?_
  · let v := fun i : {v // ok v} ↦ i.val.val
    apply strictModularity_aux_accepted (E := F.on ok) v
      (fun i ↦ by change F.oracle i.val = _; rw [ho]; rfl) _ (fun i ↦ pos i.val)
      (fun i ↦ i.property)
    · apply Small.base.mono
      intro i
      change _ ≤ F.N i.val
      rw [hN]
      exact Nat.le_add_left ..
    · apply Small.budget
      intro i B h
      change F.pre i.val B at h
      rw [hP] at h
      exact (Nat.le_add_left ..).trans h
    · funext i
      change F.src i.val = _
      rw [hf]
      have yes : i.val.val.ok = true := i.property
      simp only [out, yes, ite_true]
      rfl
  · let R := F.on (fun v ↦ ¬ ok v)
    have a : Act R (fun i ↦ .pair (D.src i.val) (out i.val)) :=
      Act.arg R (funext fun i ↦ congrFun hf i.val)
    have eq (i : {v // ¬ ok v}) : Value.ipAnswer (resultOf i.val.val) = out i.val := by
      have no := Bool.eq_false_iff.mpr (show ¬ i.val.val.ok = true from i.2)
      have nz : i.val.val.u.I.n ≠ 0 := i.val.property
      simp only [strictModularity_aux_answer, nz, ite_false, out, no, Bool.false_eq_true]
      rfl
    simp only [eq]
    exact a.snd

private theorem strictModularity_aux_raise {J : InequalityIP.Trial} {d e c b : ℕ}
    (hd : d ≤ b) (he : e ≤ b) (hc : c ≤ b)
    (h : Solves p d e J.size J.input J.problem.Correct c) :
    Solves p b b J.size J.input J.problem.Correct b := by
  obtain ⟨t, out, hr, hz, ht, hw, ha⟩ := h
  exact ⟨t, out, hr, hz, ht.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)),
    hw.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) he)), ha⟩

/-- There are only finitely many addition tables of each bounded order. On each
realized table, take the coefficient for one representative of its isomorphism class. -/
private theorem strictModularity_aux_uniform (K : ℕ) {d e : ℕ → ℕ}
    (solve : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ J : InequalityIP.Trial,
      (J.base.L.G ≃+ G) → TotallyUnimodular J.problem.A →
      Solves p (d J.base.L.m) (e J.base.L.m) J.size J.input J.problem.Correct C) :
    ∃ b : ℕ, ∀ J : InequalityIP.Trial, J.base.L.m ≤ K → TotallyUnimodular J.problem.A →
      Solves p b b J.size J.input J.problem.Correct b := by
  let Tables := (m : Fin (K+1)) × (Fin m.val → Fin m.val → Fin m.val)
  let Realizes := fun (t : Tables) (J : InequalityIP.Trial) ↦
    ∃ f : Fin t.1.val ≃ J.base.L.G, ∀ i j, f (t.2 i j) = f i + f j
  have each (t : Tables) : ∃ b : ℕ, ∀ J : InequalityIP.Trial, Realizes t J →
      TotallyUnimodular J.problem.A → Solves p b b J.size J.input J.problem.Correct b := by
    by_cases h : ∃ J, Realizes t J
    · obtain ⟨J, g, hg⟩ := h
      obtain ⟨C, hC⟩ := solve J.base.L.G
      refine ⟨d t.1.val + e t.1.val + C, ?_⟩
      rintro I ⟨f, hf⟩ ht
      have iso : I.base.L.G ≃+ J.base.L.G := {
        toEquiv := f.symm.trans g
        map_add' := by
          intro x y
          obtain ⟨i, rfl⟩ := f.surjective x
          obtain ⟨j, rfl⟩ := f.surjective y
          change g (f.symm (f i + f j)) = g (f.symm (f i)) + g (f.symm (f j))
          rw [← hf, f.symm_apply_apply, f.symm_apply_apply, f.symm_apply_apply, hg] }
      have hm : I.base.L.m = t.1.val := by
        simpa using Fintype.card_congr (I.base.L.e.trans f.symm)
      exact strictModularity_aux_raise (J := I) (by rw [hm]; omega) (by rw [hm]; omega)
        (by omega) (hC I iso ht)
    exact ⟨0, fun J hJ ↦ (h ⟨J,hJ⟩).elim⟩
  choose b hb using each
  refine ⟨Finset.univ.sup b, fun J hJ ht ↦ ?_⟩
  let f := J.base.L.e
  let t : Tables := ⟨⟨J.base.L.m, Nat.lt_succ_of_le hJ⟩, fun i j ↦ f.symm (f i + f j)⟩
  have le := Finset.le_sup (f := b) (Finset.mem_univ t)
  exact strictModularity_aux_raise (J := J) le le le
    (hb t J ⟨f, fun i j ↦ f.apply_symm_apply _⟩ ht)

/-- The labels use only indices. Their replacement by the quotient labels does
not change any rational register in the TU input. -/
private theorem strictModularity_aux_widths (Δ : ℕ) :
    ∃ r s : ℕ, ∀ u : Datum Δ, (requestOf u).width ≤ (u.I.size + u.I.input.width + 2)^r ∧
      ∀ H, (trialOf u H).input.width ≤ (u.I.size + u.I.input.width + 2)^s := by
  let E := make (fun u : Datum Δ ↦ u.I.size) (fun u ↦ u.I.input)
    (Rows.words.pull (fun u : Datum Δ ↦ u.I))
  have hi : SP E (fun u ↦ u.I.input) := Run.arg E
  have width {x : Datum Δ → Value} (h : SP E x) :
      ∃ d, ∀ u, (x u).width ≤ (u.I.size + u.I.input.width + 2)^d := by
    obtain ⟨b, _, _, he, _, hw⟩ := h.width
    exact ⟨b, fun u ↦ (hw u u.I.input.width
      ⟨le_rfl, (WithLiterals.Exec.silent (he u)).2.le.trans (Nat.zero_le _)⟩).2⟩
  obtain ⟨r, hr⟩ := width (strictModularity_aux_select (U := id) hi)
  obtain ⟨s, hs⟩ := width (strictModularity_aux_setup (U := id) (H := fun u ↦ u.I.L) hi hi.fst)
  refine ⟨r, s, fun u ↦ ⟨hr u, fun H ↦ ?_⟩⟩
  have lab {n : ℕ} (L : Labelling.{0} n) : L.input.width = 0 := by
    simp [Labelling.input, Value.width, Value.fixedTable, Value.labels, Value.groupIndex]
  refine le_trans (le_of_eq ?_) (hs u)
  simp only [id, InequalityIP.Trial.input, Center.Data.input, strictModularity_aux_trial,
    Value.width, lab]

/-- Compose the two call bounds with the overhead of preparing the inputs and
recovering the answer. The argument N can include the input width for the bit bound. -/
private theorem strictModularity_aux_degree (K C a b c r s j : ℕ) :
    ∃ d : ℕ, ∀ N : ℕ,
      (N + C * (N+2)^a + c * (N+K+2)^c +
        C * (N+(N+2)^r+2)^b + c * (N+K+(N+2)^s+2)^c + 2)^j ≤ (N+2)^d := by
  have n : Time (id : ℕ → ℕ) id := Small.base
  have m := n.add (.const K)
  have x := n.add (.const 2)
  have t := (Small.const C).mul (x.pow a)
  have v := (Small.const c).mul ((m.add (.const 2)).pow c)
  have w := (Small.const C).mul (((n.add (x.pow r)).add (.const 2)).pow b)
  have y := (Small.const c).mul (((m.add (x.pow s)).add (.const 2)).pow c)
  exact Time.bound (((((n.add t).add v).add w).add y).add (.const 2) |>.pow j)

private theorem strictModularity_aux_wrapper (Δ : ℕ) (q p : ICode) :
    ∃ z : ICode, ∀ K C a b c : ℕ, ∃ d e : ℕ, ∀ v : RecordOf Δ q p,
      v.H.m ≤ K →
      v.s.time ≤ C * (v.u.I.n + v.u.I.L.m + 2)^a →
      v.s.bits ≤ C * (v.u.I.n + v.u.I.L.m + (requestOf v.u).width + 2)^b →
      v.t.time ≤ c * ((trialOf v.u v.H).size + 2)^c →
      v.t.bits ≤ c * ((trialOf v.u v.H).size + (trialOf v.u v.H).input.width + 2)^c →
      v.u.I.problem.Correct (if v.ok then decodeBy v.u v.a else .infeasible) →
      Solves z d e v.u.I.size v.u.I.input v.u.I.problem.Correct := by
  obtain ⟨z, cost, exec, time, j, bits⟩ := strictModularity_aux_assemble Δ q p
  obtain ⟨i, hi⟩ := time.bound
  obtain ⟨r, s, widths⟩ := strictModularity_aux_widths Δ
  refine ⟨z, fun K C a b c ↦ ?_⟩
  obtain ⟨d, hd⟩ := strictModularity_aux_degree K C a b c r s i
  obtain ⟨e, he⟩ := strictModularity_aux_degree K C a b c r s j
  refine ⟨d, e, fun v hk hst hsb htt htb ok ↦ ?_⟩
  let n := v.u.I.size
  let w := v.u.I.input.width
  have sq : v.u.I.n + v.u.I.L.m ≤ n := by unfold n StrictIP.Data.size; omega
  have sp : (trialOf v.u v.H).size ≤ n + K := by
    change v.u.I.p + v.u.I.n + v.H.m ≤ v.u.I.p + v.u.I.n + v.u.I.L.m + K
    omega
  have st (N) (hN : n ≤ N) : v.s.time ≤ C * (N+2)^a :=
    hst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have tt (N) (hN : n ≤ N) : v.t.time ≤ c * (N+K+2)^c :=
    htt.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨cost v, _, exec v, (Seed.Integral.noCalls (exec v)).1, ?_, ?_, resultOf v, rfl, ?_⟩
  · rw [one_mul]
    apply (hi v).trans
    refine le_trans (Nat.pow_le_pow_left ?_ _) (hd n)
    change n + v.s.time + v.t.time + 2 ≤ _
    have := st n le_rfl
    have := tt n le_rfl
    omega
  · have sb : v.s.bits ≤ C * (n+w+(n+w+2)^r+2)^b := by
      have h : (requestOf v.u).width ≤ (n+w+2)^r := (widths v.u).1
      exact hsb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have tb : v.t.bits ≤ c * (n+w+K+(n+w+2)^s+2)^c := by
      have h : (trialOf v.u v.H).input.width ≤ (n+w+2)^s := (widths v.u).2 _
      exact htb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [one_mul]
    apply (bits v (w + v.s.bits + v.t.bits) le_rfl).trans
    refine le_trans (Nat.pow_le_pow_left ?_ _) (he (n+w))
    change n + v.s.time + v.t.time + (w + v.s.bits + v.t.bits) + 2 ≤ _
    have := st (n+w) (Nat.le_add_right ..)
    have := tt (n+w) (Nat.le_add_right ..)
    omega
  · unfold strictModularity_aux_answer
    split
    · exact strictModularity_aux_emptyCorrect _ ‹_›
    exact ok

/-- Theorem 1.4 (Strictly Δ-modular integer programming).
For fixed positive Δ and fixed G, solve (1.2) in deterministic strongly polynomial time when A has
full column rank and every nonzero maximal minor has magnitude Δ. -/
theorem strictModularity (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ p : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data, (I.L.G ≃+ G) → Strict I.A Δ →
        Solves p d e I.size I.input I.problem.Correct := by
  obtain ⟨q, a, b, _, _, quotient⟩ := integralityAndLabel.2.1 Δ
  obtain ⟨p, f, g, _, _, optimize⟩ := inequalitiesAndCoordinateBounds
  obtain ⟨z, wrap⟩ := strictModularity_aux_wrapper Δ q p
  refine ⟨z, ?_⟩
  intro G inst fin
  let m := Fintype.card G
  let K := Δ * m
  obtain ⟨C, hC⟩ := quotient G
  obtain ⟨c, hc⟩ := strictModularity_aux_uniform K optimize
  obtain ⟨d, e, run⟩ := wrap K C (a m) (b m) c
  refine ⟨d, e, ?_⟩
  intro I iso h
  let u : Datum Δ := ⟨I,h⟩
  have hm : I.L.m = m := labellingOrder iso
  have call : Runs q (a m) (b m) (I.n + I.L.m) (requestOf u)
      (QuotientReply I.L (basisOf u)) C := by
    rw [← hm]
    exact hC I.n I.L (basisOf u) iso (strictModularity_aux_nonsingular u)
      (strictModularity_aux_det u).le
  obtain ⟨s, out, hq, _, ht, hw, reply⟩ := call
  rcases reply with ⟨rfl, reject⟩ | ⟨H, rfl, hH⟩
  · let v : RecordOf Δ q p :=
      ⟨u, false, I.L, s, ⟨0,0,0,0⟩, .infeasible, hq, by simp⟩
    have hK : I.L.m ≤ K := hm.le.trans (Nat.le_mul_of_pos_left _ hΔ)
    exact run v hK ht hw (Nat.zero_le _) (Nat.zero_le _)
      (show I.problem.Correct .infeasible from fun x hx ↦ reject ⟨x, hx.2.2.2⟩)
  · have hK : H.m ≤ K := by
      rw [hH.1, strictModularity_aux_det]
      apply Nat.mul_le_mul_left
      exact (Set.ncard_le_card _).trans_eq
        ((Nat.card_congr iso.toEquiv).trans Nat.card_eq_fintype_card)
    obtain ⟨t, _, hp, _, ht', hw', a', rfl, ha⟩ :=
      hc (trialOf u H) hK (strictModularity_aux_tu u)
    let v : RecordOf Δ q p := ⟨u, true, H, s, t, a', hq, fun _ ↦ hp⟩
    exact run v hK ht hw ht' hw' (strictModularity_aux_correct u H hH a' ha)

end GroupConstrainedIP

end GroupOptimization
