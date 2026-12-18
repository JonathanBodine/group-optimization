import Mathlib.Data.Rat.Cast.Order
import Challenges.Model

/-! # Deterministic batches of oracle requests -/

noncomputable section
namespace GroupOptimization.GroupSFM.Machine

variable {n : ℕ}

/-! ### Counting the solver calls

A request specifies its arguments uniquely. Determinism of integer execution
therefore fixes both the reply and its full cost, including the cost charged
for moving the request and reply. -/

section
variable {x y : Value} {a : Cost} {call : Value → Cost → Value → Prop}

/-- Tabulation with a per-entry condition on the replies. -/
theorem RequestBatch.tab {body : RunSpec}
    {v : Fin n → Value} {t : Fin n → Cost} {P : Fin n → Prop}
    (h : ∀ i : Fin n, ∀ post, body (.pair x (.idx i.val)) post ↔ P i ∧ post (t i) (v i))
    (post : (Fin n → Cost) → (Fin n → Value) → Prop) :
    tabRuns body x n post ↔ (∀ i, P i) ∧ post t v := by
  induction n with
  | zero =>
    rw [tabRuns,show t = Fin.elim0 from funext fun i ↦ i.elim0,
      show v = Fin.elim0 from funext fun i ↦ i.elim0]
    simp
  | succ n ih =>
    have last := h (Fin.last n)
    simp only [Fin.val_last] at last
    rw [tabRuns,ih (P := fun i ↦ P i.castSucc) (v := Fin.init (α := fun _ ↦ Value) v)
      (t := Fin.init (α := fun _ ↦ Cost) t) (fun i ↦ h i.castSucc),last,
      Fin.snoc_init_self (α := fun _ ↦ Value) v,Fin.snoc_init_self (α := fun _ ↦ Cost) t,
      Fin.forall_fin_succ',and_assoc]

theorem RequestBatch.loop {body : RunSpec}
    {v : ℕ → Value} {t : Fin n → Cost}
    (h : ∀ i : Fin n, ∀ post, body (.pair x (.pair (.idx i.val) (v i.val))) post ↔
      post (t i) (v (i.val+1)))
    (post : (Fin n → Cost) → Value → Prop) :
    loopRuns body x (v 0) n post ↔ post t (v n) := by
  induction n with
  | zero => rw [loopRuns,show t = Fin.elim0 from funext fun i ↦ i.elim0]
  | succ n ih =>
    have last := h (Fin.last n)
    simp only [Fin.val_last] at last
    rw [loopRuns,ih (t := Fin.init (α := fun _ ↦ Cost) t) (fun i ↦ h i.castSucc),
      last,Fin.snoc_init_self (α := fun _ ↦ Cost) t]

theorem RequestBatch.exec {q : Code} (h : Exec silent q x a y) :
    ∀ post, WithRequests call q x post ↔ post a y := by
  induction h with
  | prim he =>
    intro post
    rw [WithRequests]
    refine ⟨?_,fun hp ↦ ⟨_,_,.prim he,hp⟩⟩
    rintro ⟨_,_,e,hp⟩
    cases e with
    | prim hf => cases Option.some.inj (he.symm.trans hf); exact hp
  | ask h => exact False.elim h
  | pair _ _ ih jh => intro post; rw [WithRequests,RunSpec.pair,ih,jh]
  | comp _ _ ih jh => intro post; rw [WithRequests,RunSpec.comp,ih,jh]
  | branchT _ _ ih jh | branchF _ _ ih jh =>
    intro post
    rw [WithRequests,RunSpec.branch,ih]
    exact jh _
  | tab _ _ ih jh =>
    intro post
    rw [WithRequests,RunSpec.tab,ih]
    exact (RequestBatch.tab (P := fun _ ↦ True)
      (fun i p ↦ (jh i p).trans (and_iff_right trivial).symm) _).trans (and_iff_right fun _ ↦ trivial)
  | @loop _ _ _ _ _ _ _ _ v _ _ _ ih jh kh =>
    intro post
    rw [WithRequests,RunSpec.loop,ih]
    exact (jh _).trans (RequestBatch.loop (v := v) kh _)

theorem RequestBatch.iexec {q : ICode} (h : IExec q x a y) :
    ∀ post, IWithRequests call q x post ↔ post a y := by
  induction h with
  | rational he => exact RequestBatch.exec he
  | divide hb hx hy =>
    intro post
    rw [IWithRequests]
    refine ⟨?_,fun hp ↦ ⟨_,_,.divide hb hx hy,hp⟩⟩
    rintro ⟨_,_,e,hp⟩
    cases e with
    | divide _ hx' hy' =>
      have eq := hx.symm.trans hx'
      simp only [Value.integerPair,Value.pair.injEq,Value.rat.injEq,Int.cast_inj] at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases hy.trans hy'.symm
      exact hp
  | pair _ _ ih jh => intro post; rw [IWithRequests,RunSpec.pair,ih,jh]
  | comp _ _ ih jh => intro post; rw [IWithRequests,RunSpec.comp,ih,jh]
  | branchT _ _ ih jh | branchF _ _ ih jh =>
    intro post
    rw [IWithRequests,RunSpec.branch,ih]
    exact jh _
  | tab _ _ ih jh =>
    intro post
    rw [IWithRequests,RunSpec.tab,ih]
    exact (RequestBatch.tab (P := fun _ ↦ True)
      (fun i p ↦ (jh i p).trans (and_iff_right trivial).symm) _).trans (and_iff_right fun _ ↦ trivial)
  | @loop _ _ _ _ _ _ _ _ v _ _ _ ih jh kh =>
    intro post
    rw [IWithRequests,RunSpec.loop,ih]
    exact (jh _).trans (RequestBatch.loop (v := v) kh _)

theorem RequestBatch.unique {q : ICode} {b : Cost} {z : Value}
    (h : IExec q x a y) (h' : IExec q x b z) : a = b ∧ y = z := by
  let c : Value → Cost → Value → Prop := fun _ _ _ ↦ False
  exact (RequestBatch.iexec (call := c) h (fun t r ↦ t = b ∧ r = z)).mp
    ((RequestBatch.iexec h' _).mpr ⟨rfl,rfl⟩)

end

def RequestBatch.batch : ICode :=
  .tab (.rational (.prim .len)) (.rational (.comp (.prim .get) .ask))

def RequestBatch.cost (r : Fin n → Value) (t : Fin n → Cost) :=
  let v := Value.vec n r
  Cost.join (.step v (.idx n)) (.many fun j ↦
    Cost.join (.step (.pair v (.idx j.val)) (r j)) (t j))

theorem RequestBatch.ask {call : Value → Cost → Value → Prop}
    {x y : Value} {a : Cost} {P : Prop}
    (h : ∀ t z, call x t z ↔ (t = a ∧ z = y) ∧ P) (post : Cost → Value → Prop) :
    WithRequests call .ask x post ↔ P ∧ post a y := by
  rw [WithRequests]
  constructor
  · rintro ⟨⟨t,z,ht⟩,hall⟩
    obtain ⟨⟨rfl,rfl⟩,hp⟩ := (h _ _).mp ht
    exact ⟨hp,hall _ _ ht⟩
  rintro ⟨hp,hy⟩
  refine ⟨⟨a,y,(h _ _).mpr ⟨⟨rfl,rfl⟩,hp⟩⟩,fun t z ht ↦ ?_⟩
  obtain ⟨⟨rfl,rfl⟩,_⟩ := (h _ _).mp ht
  exact hy

theorem RequestBatch.batch_spec {call : Value → Cost → Value → Prop}
    {r v : Fin n → Value} {t : Fin n → Cost} {P : Fin n → Prop}
    (h : ∀ i a y, call (r i) a y ↔ (a = t i ∧ y = v i) ∧ P i) (post : Cost → Value → Prop) :
    IWithRequests call RequestBatch.batch (.vec n r) post ↔
      (∀ i, P i) ∧ post (RequestBatch.cost r t) (.vec n v) := by
  let x := Value.vec n r
  have hl : Exec silent (.prim .len) x (.step x (.idx n)) (.idx n) := .prim rfl
  have get (i : Fin n) : Exec silent (.prim .get) (.pair x (.idx i.val))
      (.step (.pair x (.idx i.val)) (r i)) (r i) := .prim (by simp [Prim.eval,x,i.isLt])
  rw [RequestBatch.batch,IWithRequests,RunSpec.tab,
    RequestBatch.iexec (.rational hl)]
  refine RequestBatch.tab (v := v) (t := fun i ↦
    Cost.join (.step (.pair x (.idx i.val)) (r i)) (t i)) (P := P) ?_ _
  intro i post
  rw [IWithRequests,WithRequests,RunSpec.comp,RequestBatch.exec (get i)]
  exact RequestBatch.ask (h i) _

theorem RequestBatch.batch_run {idQ prep finish : ICode}
    {x out : Value} {a b c : Cost} {r v : Fin n → Value} {t : Fin n → Cost}
    {call : Value → Cost → Value → Prop} {P : Fin n → Prop}
    (ha : IExec idQ x a x) (hb : IExec prep x b (.vec n r))
    (hc : IExec finish (.pair x (.vec n v)) c out)
    (h : ∀ i d y, call (r i) d y ↔ (d = t i ∧ y = v i) ∧ P i) (post : Cost → Value → Prop) :
    IWithRequests call (.comp (.pair idQ (.comp prep RequestBatch.batch)) finish)
      x post ↔ (∀ i, P i) ∧ post
        ((Cost.pair a (b.join (RequestBatch.cost r t)) x (.vec n v)).join c) out := by
  rw [IWithRequests,RunSpec.comp,IWithRequests,RunSpec.pair,RequestBatch.iexec ha,
    IWithRequests,RunSpec.comp,RequestBatch.iexec hb,
    RequestBatch.batch_spec h,RequestBatch.iexec hc]

theorem RequestBatch.batch_calls {r : Fin n → Value} {t : Fin n → Cost}
    (h : ∀ j, (t j).calls = 1) :
    (RequestBatch.cost r t).calls = n := by
  simp [RequestBatch.cost,Cost.join,Cost.step,Cost.many,h]

end GroupOptimization.GroupSFM.Machine
