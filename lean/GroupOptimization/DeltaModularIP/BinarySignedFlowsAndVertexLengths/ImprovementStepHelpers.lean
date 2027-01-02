import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.ConeOfChanges
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.TernaryExtendedFormulation
import GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

theorem numberOfImprovements_aux_flip (H : SignedGraph (Fin n) (Fin m))
    (y z : Fin m → ℤ) (hy : Binary y) :
    H.incidence *ᵥ Cone.Moves.toggle y z = H.incidence *ᵥ y + changedIncidence H y *ᵥ z := by
  funext v
  simp only [Pi.add_apply,mulVec,dotProduct,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hy i with h|h <;> simp [Cone.Moves.toggle,changedIncidence,h]
  ring

theorem numberOfImprovements_aux_cost (c y z : Fin m → ℤ) (hy : Binary y) :
    c ⬝ᵥ Cone.Moves.toggle y z = c ⬝ᵥ y + changedCost c y ⬝ᵥ z := by
  have h : Cone.Moves.price c y = changedCost c y := by
    funext i
    rcases hy i with h|h <;> simp [Cone.Moves.price,changedCost,h]
  rw [← h]
  exact Cone.Moves.cost_add c y z hy

section

open Shared Shared.Flow.Cone.Tariff Shared.Stable
open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

def improvementStep_aux_answer (w x : Fin m → ℤ) : Value :=
  if w ⬝ᵥ x < 0 then .pair (.bit false) (.mask (univ.filter fun i ↦ x i = 1))
  else .bit true

theorem improvementStep_aux_norm (x : Fin m → ℤ) (h : Cone.bits x) :
    (∑ i, |x i|) = gain x := by
  exact sum_congr rfl fun i _ ↦ abs_of_nonneg (by rcases h i with a|a <;> omega)

/-- The dual program tests the projected directions of the extended cone.
Every change can be used in the comparison, including the zero direction. -/
theorem improvementStep_aux_lift (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (y : Fin m → ℤ) (hy : Feasible H b y) (x : Fin m → ℤ) :
    Change H y x ↔ Cone.bits x ∧ ∃ a, ((fun i ↦ (x i : ℝ)),a) ∈ extendedCone H y := by
  constructor
  · intro h
    obtain ⟨_,ext⟩ := ternaryExtendedFormulation
    have mem : (fun i ↦ (x i : ℝ)) ∈ Prod.fst '' extendedCone H y := by
      rw [(ext H hH b y hy).1,coneOfChanges H hH b y hy]
      exact PointedCone.subset_hull ⟨x,h,rfl⟩
    obtain ⟨⟨_,a⟩,ha,rfl⟩ := mem
    exact ⟨h.1,a,ha⟩
  rintro ⟨bx,a,ha⟩
  refine ⟨bx,funext fun i ↦ ?_⟩
  have h := congrFun ha.2.1 i
  simp only [mulVec,dotProduct,map_apply,Int.coe_castRingHom,Pi.zero_apply] at h ⊢
  exact_mod_cast h

theorem improvementStep_aux_correct (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (c y : Fin m → ℤ) (hy : Feasible H b y)
    {z : Fin m → ℤ} {p a : ℤ}
    (h : Density (coneOfChanges_aux_darts H hH y) (Box.tilt m (changedCost c y)) z p a) :
    StepReply H b c y (improvementStep_aux_answer (changedCost c y) (extract z a)) := by
  let w := changedCost c y
  let x := extract z a
  have hx := improving h
  have ch : Change H y x :=
    ⟨hx.1,(coneOfChanges_aux_flux H hH y x).symm.trans hx.2.1⟩
  have lift := improvementStep_aux_lift H hH b y hy
  have flow (u) (hu : Cone.bits u ∧ ∃ r, ((fun i ↦ (u i : ℝ)),r) ∈ extendedCone H y) :
      Cone.flux (coneOfChanges_aux_darts H hH y) u = 0 :=
    (coneOfChanges_aux_flux H hH y u).trans ((lift u).mpr hu).2
  by_cases hn : w ⬝ᵥ x < 0
  · refine .inr ⟨fun best ↦ ?_,univ.filter fun i ↦ x i = 1,ite_eq_left hn,?_⟩
    · have feas : Feasible H b (Cone.Moves.toggle y x) := by
        refine ⟨Cone.Moves.toggle_bits _ _ ch.1,?_⟩
        rw [numberOfImprovements_aux_flip _ _ _ hy.1,hy.2,ch.2,add_zero]
      have hi := best.2 _ feas
      rw [numberOfImprovements_aux_cost _ _ _ hy.1] at hi
      exact hn.not_ge (by change 0 ≤ changedCost c y ⬝ᵥ x; linarith)
    have ha : a < 0 := by
      by_contra no
      have ex : x = 0 := by ext; simp [x,extract,no]
      simp [ex] at hn
    obtain ⟨bx,_,pos,eq⟩ := Cone.Tariff.choose h ha
    let F := univ.filter fun i ↦ x i = 1
    have ix : indicator F = x := by
      funext i
      rcases ch.1 i with u|u <;> simp [indicator,F,u]
    have count : (F.card : ℤ) = gain x := by
      conv => rhs; rw [← ix]
      simp [gain,indicator]
    have hp : (0 : ℚ) < gain x := by exact_mod_cast pos
    change F.Nonempty ∧ Change H y (indicator F) ∧ _
    rw [ix]
    refine ⟨card_pos.mp (by exact_mod_cast (count.trans_gt pos)),ch,
      (w ⬝ᵥ x : ℤ) / (gain x : ℚ),div_neg_of_neg_of_pos (by exact_mod_cast hn) hp,
      ?_,⟨⟨x,ch,?_,by rw [improvementStep_aux_norm _ ch.1]⟩,?_⟩⟩
    · rw [show (F.card : ℚ) = gain x by exact_mod_cast count,mul_div_cancel₀ _ hp.ne']
    · intro e
      rw [e,dotProduct_zero] at hn
      exact lt_irrefl _ hn
    · rintro v ⟨u,hu,ne,rfl⟩
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      have pu : (0 : ℚ) < gain u := by
        exact_mod_cast mass_pos hu.1 ((hu.1 j).resolve_left hj)
      rw [improvementStep_aux_norm _ hu.1,div_le_div_iff₀ hp pu,mul_comm,mul_comm _ (gain x : ℚ)]
      exact_mod_cast average h bx eq hu.1 (flow u ((lift u).mp hu))
  refine .inl ⟨ite_eq_right hn,hy,fun u hu ↦ ?_⟩
  let r := Cone.Moves.toggle y u
  have hr : Change H y r := by
    refine ⟨Cone.Moves.toggle_bits _ _ hu.1,?_⟩
    have e := numberOfImprovements_aux_flip H y r hy.1
    rw [show Cone.Moves.toggle y r = u from Cone.Moves.toggle_twice _ _,hu.2,hy.2] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have bound := hx.2.2.2 r hr.1 (flow r ((lift r).mp hr))
  have cost := numberOfImprovements_aux_cost c y r hy.1
  rw [show Cone.Moves.toggle y r = u from Cone.Moves.toggle_twice _ _] at cost
  rw [cost]
  exact le_add_of_nonneg_right ((mul_nonneg (Int.natCast_nonneg _) (not_lt.mp hn)).trans bound)

structure improvementStep_aux_Input where
  n : ℕ
  m : ℕ
  H : SignedGraph (Fin n) (Fin m)
  loopless : Loopless H
  b : Fin n → ℤ
  c : Fin m → ℤ
  y : Fin m → ℤ
  valid : Feasible H b y

local notation "InM" => improvementStep_aux_Input

def improvementStep_aux_size (i : InM) := i.n + i.m

def improvementStep_aux_src (i : InM) := start (stepInput i.H i.b i.c i.y)

def improvementStep_aux_graph (i : InM) := coneOfChanges_aux_darts i.H i.loopless i.y

def improvementStep_aux_w (i : InM) := changedCost i.c i.y

theorem improvementStep_aux_words :
    Time improvementStep_aux_size (fun i ↦ (improvementStep_aux_src i).words) := by
  have hn : Time improvementStep_aux_size improvementStep_aux_Input.n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hm : Time improvementStep_aux_size improvementStep_aux_Input.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hm.add hm).add (.const 1)
  have mat := ((hn.mul row).add hn).add (.const 1)
  have rhs := (hn.add hn).add (.const 1)
  have seed : Time improvementStep_aux_size (fun _ ↦ 4) := .const 4
  simp only [improvementStep_aux_src,start,stepInput,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (seed.add ((mat.add ((rhs.add ((row.add row).add (.const 1))).add
    (.const 1))).add (.const 1))).add (.const 1)

def improvementStep_aux_data (i : InM) := stepInput i.H i.b i.c i.y

theorem improvementStep_aux_graphCode {Ω : Type} {E : Env Ω} {f : Ω → InM}
    (a : SP E (fun u ↦ improvementStep_aux_data (f u))) :
    SP E (fun u ↦ Cone.graphCode (improvementStep_aux_graph (f u))) := by
  have hn := a.snd.fst.len
  have hy := a.snd.snd.snd
  unfold Cone.graphCode Value.integerMatrix Value.integerVector
  refine hn.both (Q := fun _ _ ↦ True) ?_
  refine hy.len.vec fun _ l j ↦ (hn.pull l).vector fun D t v ↦ ?_
  have val := ((((a.fst.pull l).pull t).get v).entry (j.pull t))
  have bit := (((hy.pull l).entry j).pull t).eqQ (Run.oneQ D)
  refine (bit.iteQ val.negQ val).congr fun ⟨⟨v,e⟩,r⟩ ↦ ?_
  let i := f v
  have h := congrFun (coneOfChanges_aux_flux i.H i.loopless i.y (Pi.single e 1)) r
  simp [Cone.flux,Finset.sum_apply,Pi.single_apply, mulVec,dotProduct,ite_smul,ite_apply] at h
  simp only [i] at h
  simp [improvementStep_aux_graph,h,changedIncidence,apply_ite Int.cast]

theorem improvementStep_aux_costCode {Ω : Type} {E : Env Ω} {f : Ω → InM}
    (a : SP E (fun u ↦ improvementStep_aux_data (f u))) :
    SP E (fun u ↦ .integerVector (improvementStep_aux_w (f u))) := by
  have hc := a.snd.snd.fst
  have hy := a.snd.snd.snd
  refine hy.len.vector fun D l j ↦ ?_
  have val := (hc.pull l).entry j
  have bit := ((hy.pull l).entry j).eqQ (Run.oneQ D)
  exact (bit.iteQ val.negQ val).congr fun i ↦ by
    simp [improvementStep_aux_w,changedCost,apply_ite Int.cast]

theorem improvementStep_aux_number {Ω : Type} {E : Env Ω} {I J : Ω → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (L : ∀ i, Stable.Numbering (I i)) (R : ∀ i, Stable.Numbering (J i))
    (P : ∀ i, FiniteLP.Problem (I i) (J i))
    (arg : Act E (fun i ↦ ((P i).reindex (L i).e (R i).e).input))
    (bd : ∀ i, (P i).Small 1) (ok : ∀ i, (P i).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (I i) (J i), (∀ i, (P i).Cert (Z i)) ∧
      Act E (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((R i).weights (Z i).x))
        (.pair (.rat (Z i).q) ((L i).weights (Z i).y))) := by
  obtain ⟨code,d,e,run⟩ := FiniteLP.program 1
  have dim := (indexBound arg.snd.snd.fst.len).add (indexBound arg.snd.snd.snd.len)
  obtain ⟨out,ho,reply⟩ := subroutine (q := code) (d := d) (e := e) arg dim fun i ↦
    run ((P i).reindex (L i).e (R i).e) (fun r c ↦ bd i ((L i).e r) ((R i).e c))
      ((ok i).reindex (L i).e (R i).e)
  choose z cert he using reply
  refine ⟨fun i ↦ (z i).reindex (L i).e (R i).e,
    fun i ↦ FiniteLP.Problem.unindex _ _ (cert i), actCongr ho ?_⟩
  intro i
  simp [he,FiniteLP.Witness.output,FiniteLP.Witness.reindex,Stable.Numbering.weights]

theorem improvementStep_aux_ternary (f : Fin m → Dart (Fin n)) (c : Fin m → ℤ) :
    (model f c true).Small 1 := by
  rintro (d|j|⟨i,j,d⟩) (k|v|⟨l,v⟩|⟨l,k⟩)
  all_goals
    apply Nat.size_le.mpr
    simp only [model, Matrix.of_apply, entry,cap,Values,Dart.val,Pi.sub_apply,
      atom,sgn,u,Cone.Tariff.slope,Cone.Tariff.factor,axis]
    first | decide | split_ifs <;> norm_num
  all_goals exact ((f j).diff (by grind)).elim

/-! ### Bounded, resumable computations -/

section

open Seed.Euclidean

def improvementStep_aux_saved (v : Value) : Value := .pair (.idx 0) (start v)

def improvementStep_aux_ask (v req : Value) : Value :=
  .pair (.bit false) (.pair (improvementStep_aux_saved v) req)

def improvementStep_aux_return (out : Value) := Value.pair (.bit true) out

def improvementStep_aux_bench (q : ICode) (N W d e : ℕ) (x y : Value) (K : ℕ := N) :=
  ∃ t, IExec q x t y ∧ t.time ≤ (N+2)^d ∧ t.bits ≤ (K+W+2)^e

def improvementStep_aux_charge (u : ℕ) := u + 2*(2*u+1)^2 + 3

variable {S : Type} {q : ICode} {solve : Value → Cost → Value → Prop}
  {adv : S → Value → Value → S → Prop} {fin : S → Value → Prop}
  {ok : Value → Prop} {zero : Prop} {N K W d e r w : ℕ} {x y : Value} {s : S}

def improvementStep_aux_stage (q : ICode) (solve : Value → Cost → Value → Prop)
    (adv : S → Value → Value → S → Prop) (fin : S → Value → Prop)
    (ok : Value → Prop) (zero : Prop) (N W d e r w : ℕ) (s : S) (x : Value) (K : ℕ := N) : Prop :=
  x.words ≤ (N+2)^d ∧ solverStages q solve adv fin r s x fun t out ↦
    t.time ≤ (r+1)*improvementStep_aux_charge ((N+2)^d) ∧ t.bits ≤ (K+W+max w t.seen+2)^e ∧
      (zero → t.seen = 0) ∧ ok out

theorem improvementStep_aux_mono {plan : SolverPlan r} {P Q : Cost → Value → Prop}
    (h : plan.Realized q solve x P) (le : ∀ t o, P t o → Q t o) :
    plan.Realized q solve x Q := by
  induction plan generalizing x P Q with
  | done o =>
    rw [SolverPlan.Realized] at h ⊢
    obtain ⟨t,ht,hc,h⟩ := h
    exact ⟨t,ht,hc,le _ _ h⟩
  | solve req rest ih =>
    rw [SolverPlan.Realized] at h ⊢
    obtain ⟨t,b,ht,hc,live,h⟩ := h
    exact ⟨t,b,ht,hc,live,fun a v hv ↦ ih v (h a v hv) fun _ _ ↦ le _ _⟩

theorem improvementStep_aux_done (run : improvementStep_aux_bench q N (W+w) d e x (improvementStep_aux_return y) K)
    (f : fin s y) (g : ok y) :
    improvementStep_aux_stage q solve adv fin ok zero N W d e r w s x K := by
  obtain ⟨t,ht,bt,bb⟩ := run
  have h := Seed.Integral.noCalls ht
  refine ⟨(integer_sized ht).2.1.trans bt,.done y,?_,?_⟩
  · exact f
  rw [SolverPlan.Realized]
  refine ⟨t,ht,h.1,bt.trans ?_,bb.trans (Nat.pow_le_pow_left (by omega) _),fun _ ↦ h.2,g⟩
  exact le_trans (by unfold improvementStep_aux_charge; omega : (N+2)^d ≤ improvementStep_aux_charge ((N+2)^d))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))

theorem improvementStep_aux_send {v req : Value} (ep : 1 ≤ e)
    (run : improvementStep_aux_bench q N (W+w) d e x (improvementStep_aux_ask v req) K)
    (existsReply : ∃ a z, solve req a z)
    (cont : ∀ a z, solve req a z → a = .answer req z ∧ (zero → z.width = 0) ∧
      ∃ s', adv s req z s' ∧
        improvementStep_aux_stage q solve adv fin ok zero N W d e r z.width s' (.pair (improvementStep_aux_saved v) z) K) :
    improvementStep_aux_stage q solve adv fin ok zero N W d e (r+1) w s x K := by
  obtain ⟨t,ht,bt,bb⟩ := run
  have hs := integer_sized ht
  have h := Seed.Integral.noCalls ht
  let b := improvementStep_aux_saved v
  have sub (z) (hz : ∃ a, solve req a z) := cont _ _ hz.choose_spec
  have go (z) (hz : ∃ a, solve req a z) := (sub z hz).2.2.choose_spec
  let rest := fun z ↦ if hz : ∃ a, solve req a z then (go z hz).2.2.choose else
    (SolverPlan.done (.bit false) : SolverPlan r)
  refine ⟨hs.2.1.trans bt,.solve req rest,?_,?_⟩
  · rw [SolverPlan.Valid]
    refine ⟨existsReply,fun a z hz ↦ ?_⟩
    have yes : ∃ a, solve req a z := ⟨a,hz⟩
    rw [show rest z = _ from dite_eq_left yes]
    exact ⟨_,(go z yes).1,(go z yes).2.2.choose_spec.1⟩
  rw [SolverPlan.Realized]
  refine ⟨t,b,ht,h.1,existsReply,fun a z hz ↦ ?_⟩
  have yes : ∃ a, solve req a z := ⟨a,hz⟩
  rw [show rest z = _ from dite_eq_left yes]
  apply improvementStep_aux_mono (go z yes).2.2.choose_spec.2
  rintro t' o ⟨tt,tb,ts,ho⟩
  obtain ⟨rfl,hz0,_⟩ := cont a z hz
  have wo : (improvementStep_aux_ask v req).words ≤ (N+2)^d := hs.2.2.2.1.trans bt
  have wi : (Value.pair b z).words ≤ (N+2)^d := (go z yes).2.1
  have bo : max b.width req.width ≤ t.bits := (le_max_right _ _).trans hs.2.2.2.2
  have hw : z.width ≤ (K+W+max z.width t'.seen+2)^e :=
    le_trans (by omega : z.width ≤ K+W+max z.width t'.seen+2)
      (Nat.le_self_pow (by omega) _)
  refine ⟨?_,?_,fun hh ↦ ?_,ho⟩
  · change 1 + (b.words + req.words + 1) + 1 ≤ _ at wo
    rw [Value.words] at wi
    have aa := Nat.pow_le_pow_left (by omega : req.words + z.words + 1 ≤ 2*(N+2)^d+1) 2
    have ab := Nat.pow_le_pow_left
      (by omega : 1+b.words+z.words+(b.words+z.words+1) ≤ 2*(N+2)^d+1) 2
    simp only [Cost.join,Cost.answer,Cost.step,Cost.formPair,Value.words]
    rw [Nat.succ_mul (r+1)]
    unfold improvementStep_aux_charge at *
    omega
  · have x1 := Nat.pow_le_pow_left (by omega :
        K + (W+w) + 2 ≤ K+W+max w (max t.seen (max (max z.width 0) t'.seen))+2) e
    have x2 := Nat.pow_le_pow_left (by omega :
        K + W + max z.width t'.seen + 2 ≤ K+W+max w (max t.seen (max (max z.width 0) t'.seen))+2) e
    simp only [Cost.join,Cost.answer,Cost.step,Cost.formPair,Value.width]
    omega
  · simp [Cost.join,Cost.answer,Cost.formPair,h.2,hz0 hh,ts hh]

/-! ### Charging a fixed implementation of the requests on a plan -/

private theorem improvementStep_aux_programUnique {p : Program} {a b : Cost} {x y z : Value}
    (h : p.Exec x a y) (h' : p.Exec x b z) : a = b ∧ y = z := by
  induction h generalizing b z with
  | code run => cases h' with | code run' => exact run.deterministic run'
  | pair _ _ ih jh =>
    cases h' with
    | pair k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | comp _ _ ih jh =>
    cases h' with
    | comp k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | branchT _ _ ih jh =>
    cases h' with
    | branchT k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
    | branchF k _ => cases (ih k).2
  | branchF _ _ ih jh =>
    cases h' with
    | branchT k _ => cases (ih k).2
    | branchF k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | tab _ _ ih jh =>
    cases h' with
    | tab k l =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      cases funext fun i ↦ (jh i (l i)).1
      cases funext fun i ↦ (jh i (l i)).2
      exact ⟨rfl, rfl⟩
  | @loop p q r x a b n c y _ _ _ ih jh kh =>
    cases h' with
    | @loop _ _ _ _ _ _ m d w k l t =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      obtain ⟨rfl, h0⟩ := jh l
      have he : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact h0
        | succ i si =>
          have hstep := t ⟨i, hi⟩
          simp only [← si (by omega)] at hstep
          exact (kh ⟨i, hi⟩ hstep).2
      have hc : c = d := by
        funext i
        have hstep := t i
        rw [← he i i.isLt.le] at hstep
        exact (kh i hstep).1
      rw [hc, he n le_rfl]
      exact ⟨rfl, rfl⟩
  | @whileLoop test body n last y a stepsCost _ _ _ tests steps stop =>
    suffices ∀ {w : ℕ → Value} {m : ℕ} {c d : Fin m → Cost} {final : Cost},
        w 0 = y 0 → (∀ i : Fin m, test.Exec (w i.val) (c i) (.bit true)) →
        (∀ i : Fin m, body.Exec (w i.val) (d i) (w (i.val+1))) →
        test.Exec (w m) final (.bit false) →
        (Cost.many fun i ↦ (a i).join (stepsCost i)).join last =
          (Cost.many fun i ↦ (c i).join (d i)).join final ∧ y n = w m by
      generalize hzero : y 0 = x at h'
      cases h' with
      | whileLoop u v r => exact this hzero.symm u v r
    intro w m c d final h0 u v r
    have eq : ∀ i, i ≤ n → i ≤ m → y i = w i := by
      intro i hn hm
      induction i with
      | zero => exact h0.symm
      | succ i ih =>
        have step := v ⟨i,hm⟩
        rw [← ih (by omega) (by omega)] at step
        exact (steps ⟨i,hn⟩ step).2
    have same : n = m := by
      rcases lt_trichotomy n m with lt|e|lt
      · have h := u ⟨n,lt⟩
        rw [← eq n le_rfl lt.le] at h
        cases (stop h).2
      · exact e
      rw [← eq m lt.le le_rfl] at r
      cases (tests ⟨m,lt⟩ r).2
    subst m
    have ht : a = c := by
      funext i
      have h := u i
      rw [← eq _ i.isLt.le i.isLt.le] at h
      exact (tests i h).1
    have hs : stepsCost = d := by
      funext i
      have h := v i
      rw [← eq _ i.isLt.le i.isLt.le] at h
      exact (steps i h).1
    have endEq := eq n le_rfl le_rfl
    rw [← endEq] at r
    rw [ht,hs,(stop r).1,endEq]
    exact ⟨rfl,rfl⟩

def improvementStep_aux_solverWorks (solver : Program) (data : Value)
    (solve check : Value → Cost → Value → Prop) (T B : ℕ) (req : Value) :=
  ∃ t z, solver.Exec (.pair data req) t z ∧ t.silent ∧ t.time ≤ T ∧ t.bits ≤ B ∧
    (Value.pair data req).words ≤ t.time ∧ (Value.pair data req).width ≤ t.bits ∧
    z.width ≤ t.bits ∧ solve req (.answer req z) z ∧ check req t z

def improvementStep_aux_solverRun (solver : Program) (data : Value) (solve check : Value → Cost → Value → Prop)
    (request : Value) (cost : Cost) (reply : Value) : Prop :=
  ∃ a t, solve request a reply ∧ solver.Exec (.pair data request) t reply ∧ t.calls = 0 ∧
    check request t reply ∧ cost = a.join ((Cost.formPair data request).join t)

def improvementStep_aux_solverOverhead (T : ℕ) := (2*T)^2 + T + 2

/-- A solver sees only requests of the indicated form. Determinism makes the bounds
on the exhibited computation apply to every execution in the charged relation. -/
theorem improvementStep_aux_chargePlan {allowed : Value → Prop} {plan : SolverPlan r}
    {P : Cost → Value → Prop} {solver : Program} {check : Value → Cost → Value → Prop} {data : Value} {T B : ℕ}
    (cost : ∀ req a z, solve req a z → a = .answer req z)
    (impl : ∀ req, allowed req → improvementStep_aux_solverWorks solver data solve check T B req)
    (valid : plan.Valid solve (fun s req z u ↦ allowed req ∧ adv s req z u) fin s)
    (real : plan.Realized q solve x P) :
    plan.Valid solve adv fin s ∧
    plan.Served solve (improvementStep_aux_solverRun solver data solve check) ∧
    plan.Realized q (improvementStep_aux_solverRun solver data solve check) x fun t out ↦
      ∃ a, P a out ∧ t.time ≤ a.time + r * improvementStep_aux_solverOverhead T ∧
        t.bits ≤ max a.bits B ∧ a.seen ≤ B ∧ t.seen = a.seen := by
  induction plan generalizing x s P with
  | done out =>
    rw [SolverPlan.Realized] at real ⊢
    obtain ⟨t,ht,hc,h⟩ := real
    exact ⟨valid,trivial,t,ht,hc,t,h,Nat.le_add_right ..,le_max_left ..,
      (Seed.Integral.noCalls ht).2.le.trans (Nat.zero_le _),rfl⟩
  | @solve r req rest ih =>
    rw [SolverPlan.Valid] at valid
    rw [SolverPlan.Realized] at real
    obtain ⟨⟨a,z,hz⟩,next⟩ := valid
    obtain ⟨t,b,ht,hc,_,more⟩ := real
    obtain ⟨_,⟨ha,_⟩,_⟩ := next a z hz
    obtain ⟨u,y,hu,quiet,ut,ub,xw,xb,yb,hy,checked⟩ := impl req ha
    have step (a z) (h : solve req a z) :=
      ih z (next a z h).choose_spec.2 (more a z h)
    constructor
    · rw [SolverPlan.Valid]
      exact ⟨⟨a,z,hz⟩,fun a z h ↦ ⟨_,(next a z h).choose_spec.1.2,(step a z h).1⟩⟩
    constructor
    · rw [SolverPlan.Served]
      exact ⟨⟨_,y,_,u,hy,hu,quiet.1,checked,rfl⟩,fun a z h ↦ (step a z h).2.1⟩
    rw [SolverPlan.Realized]
    refine ⟨t,b,ht,hc,⟨_,y,_,u,hy,hu,quiet.1,checked,rfl⟩,?_⟩
    rintro _ z ⟨a,v,h,hv,_,_,rfl⟩
    obtain ⟨rfl,rfl⟩ := improvementStep_aux_programUnique hu hv
    apply improvementStep_aux_mono (step a y h).2.2
    rintro t' out ⟨a',ok,time,bits,seen,eq⟩
    refine ⟨_,ok,?_,?_,?_,?_⟩
    · have size := xw.trans ut
      rw [Value.words] at size
      have bound : (Cost.formPair data req).time ≤ (2*T)^2 :=
        Nat.pow_le_pow_left (by rw [Value.words]; omega) _
      rw [Nat.succ_mul r]
      simp only [Cost.join, improvementStep_aux_solverOverhead] at time ⊢
      omega
    · have width : (Cost.formPair data req).bits ≤ B := xb.trans ub
      simp only [Cost.join]
      omega
    · have width := yb.trans ub
      simp only [Cost.join, cost req a y h, Cost.answer, Cost.formPair,
        (Seed.Integral.noCalls ht).2]
      omega
    · simp [Cost.join,Cost.formPair,quiet.2,eq]

theorem improvementStep_aux_chargedTime {I : Type*} {size limit : I → ℕ} (lim : Time size limit)
    (d l : ℕ) :
    ∃ D, ∀ i, (size i + 2)^d + limit i * improvementStep_aux_solverOverhead ((size i + 2)^l) ≤
      (size i + 2)^D := by
  have a : Time size (fun i ↦ size i + 2) := Small.base.add (.const 2)
  have b := a.pow l
  exact Time.bound ((a.pow d).add
    (lim.mul (((((Small.const 2).mul b).pow 2).add b).add (.const 2))))

theorem improvementStep_aux_time {I : Type*} {size limit : I → ℕ} (lim : Time size limit) (d : ℕ) :
    ∃ D, ∀ i, (limit i+1)*improvementStep_aux_charge ((size i+2)^d) ≤ (size i+2)^D := by
  have u : Time size (fun i ↦ (size i+2)^d) := (Small.base.add (.const 2)).pow d
  exact Time.bound ((lim.add (.const 1)).mul ((u.add ((Small.const 2).mul
    ((((Small.const 2).mul u).add (.const 1)).pow 2))).add (.const 3)))

end

section

def improvementStep_aux_tag : ICode :=
  let a := ICode.comp (.rational (.prim .fst)) (.rational (.prim .fst))
  .comp (.pair a (.comp (.pair a a) (.rational (.prim .sub)))) (.rational (.prim .eq))

end
end
end GroupOptimization.DeltaModularIP
end
