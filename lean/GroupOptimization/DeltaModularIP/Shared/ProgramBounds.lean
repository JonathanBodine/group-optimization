import Challenges.DeltaModularIP.Algorithms
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Begin

/-! # Composition of polynomially bounded programs

The same execution supplies the running time, absence of oracle calls and register
width bound. A subroutine can be invoked on a computed input, retaining the data
needed to recover a solution on the original instance.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.ProgramBounds

open GroupSFM GroupSFM.Machine GroupConstrainedIP.Certificates
open scoped Classical

/-- In a loop with a computed test the final test reads the output state. -/
theorem execSize {q : Program} {x y : Value} {a : Cost}
    (h : q.Exec x a y) :
    x.words ≤ a.time ∧ x.width ≤ a.bits ∧ y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | code h => exact (Seed.Euclidean.integer_sized h).2
  | pair _ _ ih jh =>
    simp only [Cost.pair, Cost.join, Value.words, Value.width]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ n b y _ _ ih jh =>
    have hw : (Value.vec n y).words ≤ (Cost.many b).time := by
      have hs : ∑ i, (y i).words ≤ ∑ i, (b i).time :=
        Finset.sum_le_sum fun i _ ↦ (jh i).2.2.1
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (n + 1)
      simp only [Value.words, Cost.many]
      omega
    have hb : (Value.vec n y).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.2.2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ b n c y _ _ _ ih jh kh =>
    have hy : (y n).words ≤ (b.join (.many c)).time ∧
        (y n).width ≤ (b.join (.many c)).bits := by
      cases n with
      | zero => simp only [Cost.join]; omega
      | succ n =>
        have ht := kh ⟨n, Nat.lt_succ_self n⟩
        have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
        simp only [Cost.join] at *
        omega
    simp only [Cost.join] at *
    omega
  | @whileLoop _ _ n _ y a b _ _ _ ih _ kh =>
    cases n with
    | zero => simp only [Cost.join]; omega
    | succ n =>
      have h₀ := ih 0
      simp only [Fin.val_zero] at h₀
      have hm := Cost.many_le (a := fun i ↦ (a i).join (b i)) 0
      simp only [Cost.join] at *
      omega

section

variable {Ω : Type*} {E : Env Ω} {x : Ω → Value} {P : Ω → Value → Prop}

def ComputesProgram (E : Env Ω)
    (P : Ω → Value → Prop) : Prop :=
  ∃ (q : Program) (t : Ω → Cost) (y : Ω → Value),
    (∀ i, q.Exec (E.src i) (t i) (y i)) ∧ (∀ i, (t i).calls = 0) ∧
    Time E.N (fun i ↦ (t i).time) ∧ Small E.N E.pre (fun i ↦ (t i).bits) ∧
    ∀ i, P i (y i)

local notation "ComputesP" => ComputesProgram

theorem call {q : Program} {d e : ℕ}
    {s : Ω → ℕ} (h : Act E (fun i ↦ start (x i))) (hs : Time E.N s)
    (run : ∀ i, StrongRun q d e (s i) (x i) (P i)) : ComputesP E P := by
  obtain ⟨p,hp⟩ := h
  have width := hp.out.2
  obtain ⟨a,ha,ht,hw⟩ := hp
  choose b z hb hc bt bw ok using run
  refine ⟨.comp (.code p) q, fun i ↦ (a i).join (b i), z,
    fun i ↦ .comp (.code (ha i)) (hb i),
    fun i ↦ by simp [Cost.join, (Seed.Integral.noCalls (ha i)).1, hc i],
    (ht.add (((hs.add (.const 2)).pow d).mono bt)).add (.const 1),
    hw.max ((((hs.of_time.add width).add (.const 2)).pow e).mono bw), ok⟩

/-- Save the reduction data across a call, then charge recovery on the actual reply. -/
theorem recover {Q : Ω → Value → Prop}
    (h : Act E x) (k : ComputesP E Q)
    (body : ∀ (z : Ω → Value), (∀ i, Q i (z i)) →
      ∀ D : Env Ω, D.N = E.N → D.pre = E.pre → Act D x → Act D z → ComputesP D P) : ComputesP E P := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,b,z,hb,hc,bt,bw,ok⟩ := k
  have hx := hp.out
  have hz : Seed.Integral.Fits E.N E.pre z :=
    ⟨bt.mono fun i ↦ (execSize (hb i)).2.2.1,
     bw.mono fun i ↦ (execSize (hb i)).2.2.2⟩
  have words := (hx.1.add hz.1).add (.const 1)
  have bits := hx.2.max hz.2
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ (x i).pair (z i),E.pre,words,bits⟩
  have input : Act D (fun i ↦ (x i).pair (z i)) := Act.arg _ rfl
  obtain ⟨r,c,v,hr,rc,ct,cw,hv⟩ := body z ok D rfl rfl input.fst input.snd
  obtain ⟨a,ha,atime,aw⟩ := hp
  have op := ((((Small.const 1).add hx.1).add hz.1).add words).pow 2
  refine ⟨.comp (.pair (.code p) q) r,
    fun i ↦ (Cost.pair (a i) (b i) (x i) (z i)).join (c i), v,
    fun i ↦ .comp (.pair (.code (ha i)) (hb i)) (hr i), ?_,
    ((((atime.add bt).add (.const 1)).add op).add ct).add (.const 1),
    ((aw.max bw).max bits).max cw, hv⟩
  intro i
  simp [Cost.join, Cost.pair, (Seed.Integral.noCalls (ha i)).1, hc i,
    rc i]

theorem splitSmall {N z : Ω → ℕ} {S : Ω → ℕ → Prop}
    {C : Ω → Prop}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ S u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ S u.1) (fun u ↦ z u.1)) :
    Small N S z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e, fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem branch {C : Ω → Prop} [DecidablePred C]
    (test : Act E (fun i ↦ .bit (decide (C i))))
    (yes : ComputesP (E.on C) (fun i ↦ P i.val))
    (no : ComputesP (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) : ComputesP E P := by
  obtain ⟨p,a,ha,ht,hw⟩ := test
  obtain ⟨q,b,y,hb,hc,bt,bw,hy⟩ := yes
  obtain ⟨r,c,z,hr,rc,ct,cw,hz⟩ := no
  let v := fun u ↦ if t : C u then y ⟨u, t⟩ else z ⟨u, t⟩
  let d := fun u ↦ if t : C u then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := funext fun u ↦ by simp [d,u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := funext fun u ↦ by simp [d,u.2]
  have td : Time E.N (fun u ↦ (d u).time) := by
    apply splitSmall (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply splitSmall (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨.branch (.code p) q r, fun u ↦ (a u).join (d u), v, ?_, ?_,
    (ht.add td).add (.const 1), hw.max wd, ?_⟩
  · intro u
    have hh := ha u
    by_cases h : C u
    · simp only [decide_eq_true h] at hh
      simp only [d,v,dite_eq_left h]
      exact .branchT (.code hh) (hb ⟨u,h⟩)
    · simp only [decide_eq_false h] at hh
      simp only [d,v,dite_eq_right h]
      exact .branchF (.code hh) (hr ⟨u,h⟩)
  · intro u
    simp only [Cost.join, (Seed.Integral.noCalls (ha u)).1, zero_add, d]
    split
    · exact hc ⟨u,by assumption⟩
    · exact rc ⟨u,by assumption⟩
  intro u
  unfold v
  split
  · exact hy ⟨u,by assumption⟩
  · exact hz ⟨u,by assumption⟩

end

variable {Ω Δ : Type*} {E : Env Ω} {x y z : Ω → Value}

/-- Polynomial time and register bounds for an oracle-free family of runs. -/
def Fast (E : Env Ω) (y : Ω → Value) : Prop :=
  ∃ (p : Program) (a : Ω → Cost), (∀ i, p.Exec (E.src i) (a i) (y i)) ∧
    (∀ i, (a i).calls = 0) ∧ Time E.N (fun i ↦ (a i).time) ∧
    Small E.N E.pre (fun i ↦ (a i).bits)

def Solves (E : Env Ω) (P : Ω → Value → Prop) : Prop :=
  ∃ y, Fast E y ∧ ∀ i, P i (y i)

theorem Fast.act (h : Act E y) : Fast E y := by
  obtain ⟨p,a,f,t,w⟩ := h
  exact ⟨.code p,a,fun i ↦ .code (f i),fun i ↦ (Seed.Integral.noCalls (f i)).1,t,w⟩

theorem Fast.fit (h : Fast E y) : Seed.Integral.Fits E.N E.pre y := by
  obtain ⟨_,_,he,_,ht,hw⟩ := h
  exact ⟨ht.mono fun i ↦ (execSize (he i)).2.2.1, hw.mono fun i ↦ (execSize (he i)).2.2.2⟩

theorem Fast.pair (h : Fast E x) (k : Fast E y) : Fast E (fun i ↦ .pair (x i) (y i)) := by
  have hx := h.fit
  have hy := k.fit
  obtain ⟨p,a,f,fc,ft,fw⟩ := h
  obtain ⟨q,b,g,gc,gt,gw⟩ := k
  have words := (hx.1.add hy.1).add (.const 1)
  have op := ((((Small.const 1).add hx.1).add hy.1).add words).pow 2
  exact ⟨.pair p q,_,fun i ↦ .pair (f i) (g i),
    fun i ↦ by simp [Cost.pair, Cost.join, fc i, gc i],
    ((ft.add gt).add (.const 1)).add op, (fw.max gw).max (hx.2.max hy.2)⟩

theorem Fast.comp (h : Fast E x) {p : Program} {a : Ω → Cost}
    (he : ∀ i, p.Exec (x i) (a i) (y i)) (hc : ∀ i, (a i).calls = 0)
    (ht : Time E.N fun i ↦ (a i).time) (hw : Small E.N E.pre fun i ↦ (a i).bits) :
    Fast E y := by
  obtain ⟨q,b,f,fc,ft,fw⟩ := h
  exact ⟨.comp q p,_,fun i ↦ .comp (f i) (he i),
    fun i ↦ by simp [Cost.join, fc i, hc i], (ft.add ht).add (.const 1), fw.max hw⟩

theorem Fast.fst (h : Fast E (fun i ↦ .pair (x i) (y i))) : Fast E x := by
  obtain ⟨_,he,ht,hw⟩ := h.fit.first
  exact h.comp (fun i ↦ .code (he i)) (fun i ↦ (Seed.Integral.noCalls (he i)).1) ht hw

theorem Fast.snd (h : Fast E (fun i ↦ .pair (x i) (y i))) : Fast E y := by
  obtain ⟨_,he,ht,hw⟩ := h.fit.second
  exact h.comp (fun i ↦ .code (he i)) (fun i ↦ (Seed.Integral.noCalls (he i)).1) ht hw

theorem Fast.arg (E : Env Ω) (h : E.src = fun i ↦ .pair (x i) (y i)) :
    Fast E (fun i ↦ .pair (x i) (y i)) := .act (Act.arg E h)

theorem Fast.on (h : Fast E x) (C : Ω → Prop) :
    Fast (E.on C) fun i ↦ x i.val := by
  obtain ⟨p,a,f,fc,ft,fw⟩ := h
  exact ⟨p,_,fun i ↦ f i.val, fun i ↦ fc i.val,ft.pull Subtype.val,fw.pull Subtype.val⟩

theorem Fast.congr (h : Fast E x) (eq : ∀ i, x i = y i) : Fast E y :=
  funext eq ▸ h

theorem Fast.isp (unit : Fast E (fun _ ↦ Seed.seed true))
    (h : Fast E x) (body : ∀ D : Env Ω, (∀ i, D.oracle i = silent) → SP D x → ISP D y) :
    Fast E y := by
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,h.fit.1,h.fit.2⟩
  obtain ⟨p, a, he, ht, hw⟩ := Seed.Integral.simulated (body D (fun _ ↦ rfl) (Run.arg D))
  exact (unit.pair h).comp (fun i ↦ .code (he i)) (fun i ↦ (Seed.Integral.noCalls (he i)).1)
    ht hw

theorem Fast.sp (unit : Fast E (fun _ ↦ Seed.seed true))
    (h : Fast E x) (body : ∀ D : Env Ω, SP D x → SP D y) : Fast E y :=
  Fast.isp unit h fun D hs hx ↦ (body D hx).integer hs

theorem Fast.call {q : Program} {d e : ℕ} {s : Ω → ℕ} {P : Ω → Value → Prop}
    (h : Fast E (fun i ↦ start (x i))) (hs : Time E.N s)
    (run : ∀ i, StrongRun q d e (s i) (x i) (P i)) : Solves E P := by
  choose b z hb hc bt bw ok using run
  exact ⟨z,h.comp hb hc (((hs.add (.const 2)).pow d).mono bt)
    ((((hs.of_time.add h.fit.2).add (.const 2)).pow e).mono bw),ok⟩

theorem Fast.branch {C : Ω → Prop} [DecidablePred C]
    (test : Fast E (fun i ↦ .bit (decide (C i))))
    (yes : Fast (E.on C) (fun i ↦ y i.val))
    (no : Fast (E.on fun i ↦ ¬ C i) (fun i ↦ y i.val)) : Fast E y := by
  obtain ⟨p,a,ha,ac,ht,hw⟩ := test
  obtain ⟨q,b,hb,bc,bt,bw⟩ := yes
  obtain ⟨r,c,hc,cc,ct,cw⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := funext fun u ↦ by simp [d,u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := funext fun u ↦ by simp [d,u.2]
  have td : Time E.N (fun u ↦ (d u).time) := by
    apply splitSmall (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply splitSmall (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨.branch p q r, fun u ↦ (a u).join (d u), ?_, ?_,
    (ht.add td).add (.const 1), hw.max wd⟩
  · intro u
    have hh := ha u
    dsimp only at hh ⊢
    by_cases h : C u
    · rw [decide_eq_true h] at hh
      rw [show d u = _ from congrFun db ⟨u,h⟩]
      exact .branchT hh (hb ⟨u,h⟩)
    · rw [decide_eq_false h] at hh
      rw [show d u = _ from congrFun dc ⟨u,h⟩]
      exact .branchF hh (hc ⟨u,h⟩)
  · intro u
    simp only [Cost.join, ac u, zero_add, d]
    split
    · exact bc ⟨u,by assumption⟩
    · exact cc ⟨u,by assumption⟩

theorem Solves.branch {C : Ω → Prop} [DecidablePred C] {P : Ω → Value → Prop}
    (test : Fast E (fun i ↦ .bit (decide (C i))))
    (yes : Solves (E.on C) (fun i ↦ P i.val))
    (no : Solves (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) : Solves E P := by
  obtain ⟨u,hu,pu⟩ := yes
  obtain ⟨v,hv,pv⟩ := no
  refine ⟨fun i ↦ if h : C i then u ⟨i,h⟩ else v ⟨i,h⟩, test.branch ?_ ?_, ?_⟩
  · exact hu.congr fun i ↦ by simp [i.2]
  · exact hv.congr fun i ↦ by simp [i.2]
  · intro i
    dsimp only
    split
    · exact pu ⟨i,by assumption⟩
    · exact pv ⟨i,by assumption⟩

theorem Fast.pull {D : Env Δ} (h : Fast E y) (f : Δ → Ω)
    (hn : D.N = E.N ∘ f) (hp : D.pre = E.pre ∘ f) (hs : Fast D (E.src ∘ f)) :
    Fast D (y ∘ f) := by
  obtain ⟨_,_,he,hc,ht,hw⟩ := h
  exact hs.comp (fun i ↦ he (f i)) (fun i ↦ hc (f i))
    (by rw [hn]; exact ht.pull f) (by rw [hn,hp]; exact hw.pull f)

/-- Tabulate a family of calls to a single program, with the same parameters
and a variable index. This also covers an empty family of factors. -/
theorem Fast.tab {n : Ω → ℕ} {P : ∀ i, Fin (n i) → Value → Prop}
    (count : Fast E (fun i ↦ .idx (n i)))
    (body : ∀ D : Env (Steps n),
      (∀ {v}, Fast E v → Fast D (fun i ↦ v i.1)) →
      Fast D (fun i ↦ .idx i.2.val) → Solves D (fun i ↦ P i.1 i.2)) :
    ∃ v : ∀ i, Fin (n i) → Value, Fast E (fun i ↦ .vec (n i) (v i)) ∧ ∀ i j, P i j (v i j) := by
  have hn : Time E.N n := count.fit.1.mono fun i ↦ Nat.le_succ _
  have idx : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) :=
    ⟨fun _ ↦ silent, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1, ((E.words.pull Sigma.fst).add idx).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : Fast D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Fast.arg D rfl
  obtain ⟨v,⟨q,b,hb,hc,ht,hw⟩,ok⟩ := body D (fun h ↦ h.pull Sigma.fst rfl rfl hi.fst) hi.snd
  obtain ⟨p,a,ha,ca,ta,wa⟩ := count
  refine ⟨fun i j ↦ v ⟨i,j⟩,⟨.tab p q,_,fun i ↦ .tab (ha i) fun j ↦ hb ⟨i,j⟩,
    fun i ↦ ?_,?_,?_⟩,fun i j ↦ ok ⟨i,j⟩⟩
  · simp [Cost.join,Cost.many,ca,hc]
  · exact (ta.add ((Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) ht hn).add
      ((hn.add (.const 1)).pow 2))).add (.const 1)
  · exact wa.max (Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) hw)

end GroupOptimization.DeltaModularIP.ProgramBounds
