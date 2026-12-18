import GroupOptimization.CongruencySubmodular.EnumerationBatch

/-! # Batched ordinary requests with exact values and a width bound -/

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Requests

open GroupSFM GroupSFM.Machine GroupOptimization.Positive
open Limited Offers

variable {n h : ℕ} {L : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℚ}

def program : Code :=
  .branch (op .eq left (Requests.zero left))
    (.comp (.pair (empty left) (empty left)) .ask)
    (.comp pre (.comp Offers.collect post))

def input (n h : ℕ) := Value.pair (.idx n) (.idx h)
def limit (n h : ℕ) := space n h + n + h + 3
def room (n h : ℕ) :=
  limit n h + budget pre (limit n h) + rowSize n + (lengthBound n h * rowSize n + lengthBound n h + 1)
def steps (n h : ℕ) := 3 + (requirements n h).length * (8+rowCost n+1) + 2
def bill (n h : ℕ) :=
  let s := limit n h
  let r := room n h
  budget (op .eq left (Requests.zero left)) s +
    (budget (.pair (empty left) (empty left)) s + budget pre s +
      ((steps n h + 4) * Seed.unitCost r + budget post r)) + 4

theorem time : ∃ c : ℕ, ∀ n h, bill n h ≤ (n+2)^(c*(h+1)) := by
  let N := fun u : ℕ × ℕ ↦ (u.1+2)^(2*u.2+1)
  have a : Time N Prod.fst := Small.base.mono fun u ↦
    (Nat.le_add_right ..).trans (Nat.le_self_pow (by omega) _)
  have b : Time N Prod.snd := Small.base.mono fun u ↦
    (Nat.lt_two_pow_self (n := u.2)).le.trans ((Nat.pow_le_pow_left
      (show 2 ≤ u.1+2 by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have l : Time N (fun u ↦ lengthBound u.1 u.2) := Small.base.mono fun u ↦
    (Nat.pow_le_pow_left (Nat.le_succ (u.1+1)) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have s : Time N (fun u ↦ limit u.1 u.2) :=
    (((((l.mul (((Small.const 4).mul a).add (.const 6))).add l).add (.const 1)).add a).add b).add (.const 3)
  have sr := ((Small.const 2).mul a).add (.const 5)
  have row : Time N (fun u ↦ rowSize u.1) :=
    (sr.add (((a.mul sr).add a).add (.const 1))).add (.const 1)
  have r : Time N (fun u ↦ room u.1 u.2) :=
    ((s.add (budgetTime pre s)).add row).add (((l.mul row).add l).add (.const 1))
  have u := (((Small.const 8).mul r).add (.const 80)).pow 2
  have rc : Time N (fun u ↦ rowCost u.1) :=
    ((Small.const 3).add (((Small.const 3).add (a.mul (.const 10))).add (.const 2))).add (.const 2)
  have st : Time N (fun u ↦ steps u.1 u.2) :=
    ((Small.const 3).add ((l.mono fun _ ↦ reqLength).mul
      (((Small.const 8).add rc).add (.const 1)))).add (.const 2)
  have cost : Time N (fun u ↦ bill u.1 u.2) :=
    ((budgetTime _ s).add (((budgetTime _ s).add (budgetTime _ s)).add
      (((st.add (.const 4)).mul u).add (budgetTime _ r)))).add (.const 4)
  obtain ⟨c,hc⟩ := cost.bound
  refine ⟨2*c,fun n h ↦ (hc (n,h)).trans ?_⟩
  have hh : 2 ≤ N (n,h) := (show 2 ≤ n+2 by omega).trans (Nat.le_self_pow (by omega) _)
  rw [show 2*c*(h+1) = (2*h+1+1)*c by ring, pow_mul, pow_succ]
  exact Nat.pow_le_pow_left ((show N (n,h)+2 ≤ N (n,h)*2 by omega).trans
    (Nat.mul_le_mul_left _ (by omega))) _

abbrev ResultVec (n h : ℕ) := Fin (requirements n h).length → Batch n

def data (n h : ℕ) := Value.pair (.idx n) (.ofList askRow (requirements n h))
def output (bs : ResultVec n h) :=
  Value.pair (.idx n) (.vec (requirements n h).length fun i ↦ receipt (bs i))

theorem output_size (bs : ResultVec n h) : (output bs).words ≤ room n h := by
  have le : ∑ i, (receipt (bs i)).words ≤ (requirements n h).length * rowSize n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ receipt_size (bs i))
  have l : (requirements n h).length ≤ lengthBound n h := reqLength
  have := le.trans (Nat.mul_le_mul_right _ l)
  simp only [output,Value.words,room,limit]
  omega

theorem probes (hw : (data n h).words ≤ room n h) :
    Seed.Probe (oracleCall L f h) (room n h) 0 (data n h)
      (.tab Offers.count (question.comp answer))
      (fun b : ResultVec n h ↦ ∀ i, good L f ((requirements n h).get i) (b i))
      (fun b ↦ .vec (requirements n h).length fun i ↦ receipt (b i)) (steps n h)
      ((requirements n h).length * (1+n*1)) := by
  have hb : (data n h).width ≤ 0 := by
    simp [data,Value.width,Value.ofList,askRow,qwidth]
  have hn : rowSize n ≤ room n h := by unfold room; omega
  have l : (requirements n h).length ≤ room n h := by
    have hq : (requirements n h).length ≤ lengthBound n h := reqLength
    unfold room; omega
  refine Seed.Probe.tab l (count_short hw hb) ?_
  intro i
  have hm := (requirements n h).get_mem i
  have hs := (Value.list_mem (enc := askRow) hm).1
  obtain ⟨hp,hq⟩ := List.mem_product.mp hm
  exact Seed.Probe.pre (question_short hw hb i) (answer_run _ (bounded_iff.mp hp)
    (bounded_iff.mp hq) (hs.trans ((Nat.le_add_left ..).trans ((Nat.le_succ _).trans hw))) hn)

def exactList (h : ℕ) (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) :=
  ((requirements n h).flatMap (answerList L f)).map fun X ↦ (X,f X)

theorem row_correct {a : Pins (Fin n)} {b : Slot n}
    (hb : LeastAnswer (pin L a.1 a.2) f b) :
    b.toList = (answerList L f a).map fun X ↦ (X,f X) := by
  unfold answerList
  split
  next he => rw [hb.unique he.choose_spec]; rfl
  next he =>
    rcases b with _|⟨X,z⟩
    · rfl
    · exact (he ⟨X,hb.1⟩).elim

theorem result (hl : RingFamily L) (hf : SubmodularOn L f) (bs : ResultVec n h)
    (hb : ∀ i, good L f ((requirements n h).get i) (bs i)) :
    answers (List.ofFn bs) = exactList h L f := by
  have eq (i) := row_correct (a := (requirements n h).get i)
    (recover_correct hl.closed hf (hb i).1 (hb i).2)
  unfold exactList answers
  rw [List.map_flatMap,List.flatMap_def,List.flatMap_def]
  congr 1
  conv => rhs; arg 2; rw [← List.ofFn_get (requirements n h)]
  rw [List.map_ofFn,List.map_ofFn]
  exact congrArg List.ofFn (funext eq)


theorem allRows (hw : (data n h).words ≤ room n h) :
    Seed.Probe (oracleCall L f h) (room n h) 0 (data n h) Offers.collect
      (fun b : ResultVec n h ↦ ∀ i, good L f ((requirements n h).get i) (b i))
      output (1+steps n h+2) (0+(requirements n h).length * (1+n*1)) := by
  have hb : (data n h).width ≤ 0 := by simp [data,Value.width,Value.ofList,askRow,qwidth]
  have first := Seed.Probe.pure (c := oracleCall L f h) (left_short hw hb) (Nat.zero_le _)
  have both := first.pair (probes hw) (by
    intro _ _ b _
    have w := output_size b
    simp only [output,Value.words] at w ⊢
    omega)
  exact fun z out ↦ both z fun v hv ↦ out v.2 hv.2

def encode {n : ℕ} (a : Finset (Fin n) × ℚ) := Value.pair (.mask a.1) (.rat a.2)

theorem postlude (hl : RingFamily L) (hf : SubmodularOn L f) (bs : ResultVec n h)
    (hb : ∀ i, good L f ((requirements n h).get i) (bs i)) :
    ∃ t, Exec silent post (output bs) t (.ofList encode (exactList h L f)) ∧
      t.time ≤ budget post (room n h) ∧ t.bits ≤ (output bs).width := by
  have eq : output bs = .pair (.idx n) (.ofList receipt (List.ofFn bs)) := by
    unfold output Value.ofList
    refine congrArg (Value.pair _) (Value.vec_eq List.length_ofFn.symm ?_)
    intro i j he
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact congrArg (fun k ↦ receipt (bs k)) (Fin.ext he)
  have ok := postRun (n := n) (N := room n h) (h := h)
    (by unfold room limit; omega) (by unfold room limit; omega) (List.ofFn bs)
    (by rw [List.length_ofFn]; exact reqLength)
  rw [← eq, result hl hf bs hb] at ok
  obtain ⟨t,he,ht,hw,_⟩ := ok _ le_rfl (output_size bs)
  exact ⟨t,he,ht,hw⟩

def Spec (h : ℕ) (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ)
    (t : Cost) (y : Value) :=
  t.calls ≤ (n+1)^(2*h+1) ∧ t.time ≤ bill n h ∧ t.bits ≤ t.seen ∧
    y = .ofList encode (exactList h L f)

private theorem emptyCase (h : ℕ) {L : Finset (Finset (Fin 0))} {f : Finset (Fin 0) → ℚ}
    {t : Cost} (ht : t.time ≤ budget (op .eq left (Requests.zero left)) (limit 0 h))
    (tb : t.bits ≤ 0) (tc : t.calls = 0) (R : Cost → Value → Prop)
    (done : ∀ t y, Spec h L f t y → R t y) :
    WithRequests (oracleCall L f h) (.comp (.pair (empty left) (empty left)) .ask)
      (input 0 h) fun a y ↦ R (t.join a) y := by
  have e : Limited (limit 0 h) (empty left) (input 0 h) (.mask (∅ : Finset (Fin 0))) :=
    Limited.maskEmpty (by unfold limit; omega) Limited.fst
  obtain ⟨u,hu,ut,ub,_⟩ := (e.pair e) _ le_rfl (by simp [input,Value.words,limit]; omega)
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet hu
  apply Offers.ask (B := 0) (N := room 0 h) (∅,∅) (by simp) (by simp) (by unfold room; omega)
  intro b hb v hv
  have least : LeastAnswer (pin L ∅ ∅) f b := by
    rcases b with _|⟨X,z⟩
    · exact hb
    · refine ⟨⟨hb.1,fun Y _ _ i _ ↦ i.elim0⟩,hb.2⟩
  have eq : b.toList = exactList h L f := by
    have hh := row_correct (a := (∅,∅)) least
    simpa only [exactList,show requirements 0 h = [(∅,∅)] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hh
  apply done
  refine ⟨?_,?_,?_,congrArg (Value.ofList encode) eq⟩
  · simp [Cost.join,tc,(Seed.noQueries hu).1,hv.calls]
  · have w := hv.work
    rw [one_mul] at w
    simp only [Cost.join,bill,Nat.add_mul]
    omega
  · have w := hv.bits
    change u.bits ≤ 0 at ub
    simp only [Cost.join]; omega

set_option maxHeartbeats 900000 in
theorem run (h : ℕ) (hl : RingFamily L) (hf : SubmodularOn L f)
    (R : Cost → Value → Prop) (done : ∀ t y, Spec h L f t y → R t y) :
    WithRequests (oracleCall L f h) program (input n h) R := by
  have hs : n+1 ≤ limit n h := by unfold limit; omega
  have hw : (input n h).words ≤ limit n h := by simp [input,Value.words,limit]; omega
  have test : Limited (limit n h) (op .eq left (Requests.zero left))
      (input n h) (.bit (decide (n = 0))) := Limited.fst.op₂ Limited.fst.zero rfl
  obtain ⟨t,ht,tt,tb,_⟩ := test _ le_rfl hw
  rw [program,WithRequests,RunSpec.branch]
  apply Seed.quiet ht
  by_cases he : n = 0
  · subst n
    exact emptyCase h tt tb (Seed.noQueries ht).1 R done
  rw [decide_eq_false he]
  change WithRequests _ (.comp pre (.comp Offers.collect post)) _ _
  obtain ⟨u,hu,ut,ub,uw,_⟩ := preRun (Nat.pos_of_ne_zero he) hs (h := h)
    (by unfold limit; omega) _ le_rfl hw
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet hu
  rw [WithRequests,RunSpec.comp]
  apply allRows (n := n) (h := h) (uw.trans (ut.trans (by unfold room; omega)))
  intro bs hb v hv
  obtain ⟨z,hz,zt,zb⟩ := postlude hl hf bs hb
  apply Seed.quiet hz
  apply done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [Cost.join,(Seed.noQueries ht).1,(Seed.noQueries hu).1,(Seed.noQueries hz).1,
      hv.calls,zero_add,add_zero,mul_one,pow_succ,Nat.add_comm 1 n]
    exact Nat.mul_le_mul_right _ reqLength
  · have w := hv.work
    simp only [Cost.join,bill,Nat.add_mul] at w ⊢
    omega
  · have w := hv.bits
    have out := hv.out
    change t.bits ≤ 0 at tb
    change u.bits ≤ 0 at ub
    simp only [Cost.join]; omega

end GroupOptimization.CongruencySubmodular.Requests
