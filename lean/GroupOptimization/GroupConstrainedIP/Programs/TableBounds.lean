import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Begin

/-! # Bounds for programs with a degree depending on the group order -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.TableProgram

open GroupSFM.Machine Polyhedra IP Certificates

/-! ### Polynomial bounds with degrees depending on the order

The proof dimensions include a coefficient for the given group. The machine
does not read these dimensions. -/

structure Scale (Ω : Type 1) where
  m : Ω → ℕ
  t : Ω → ℕ
  w : Ω → ℕ
  le : ∀ i, t i ≤ w i


def Scale.pull {Ω Δ : Type 1} (B : Scale Ω) (f : Δ → Ω) : Scale Δ :=
  ⟨fun i ↦ B.m (f i), fun i ↦ B.t (f i), fun i ↦ B.w (f i), fun i ↦ B.le (f i)⟩

def Bound {Ω : Type 1} (m n x : Ω → ℕ) :=
  ∃ d : ℕ → ℕ, Computable d ∧ ∀ i, x i ≤ (n i + 2) ^ d (m i)


section

variable {Ω Δ : Type 1} {m n x y : Ω → ℕ}

theorem Bound.mono (h : Bound m n y) (le : ∀ i, x i ≤ y i) : Bound m n x := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun i ↦ (le i).trans (h i)⟩

theorem Bound.pull (h : Bound m n x) (f : Δ → Ω) :
    Bound (fun i ↦ m (f i)) (fun i ↦ n (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun i ↦ h (f i)⟩

theorem Bound.base : Bound m n n := ⟨fun _ ↦ 1,.const _,fun i ↦ by simp⟩

theorem Bound.const (a : ℕ) : Bound m n (fun _ ↦ a) :=
  ⟨fun _ ↦ a,.const _,fun i ↦ (Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem Bound.add (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ x i + y i := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  refine ⟨fun j ↦ d j + e j + 1,Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hd he) (.const 1), fun i ↦ ?_⟩
  have u := (h i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ (e (m i))))
  have v := (k i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ (d (m i))))
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem Bound.mul (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ x i * y i := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  exact ⟨fun j ↦ d j + e j,Primrec.nat_add.to_comp.comp hd he,fun i ↦ by
    rw [pow_add]; exact Nat.mul_le_mul (h i) (k i)⟩

theorem Bound.pow (a : Bound m n x) {e : ℕ → ℕ} (he : Computable e) :
    Bound m n fun i ↦ x i ^ e (m i) := by
  obtain ⟨d,hd,h⟩ := a
  exact ⟨fun j ↦ d j * e j,Primrec.nat_mul.to_comp.comp hd he,fun i ↦ by
    rw [pow_mul]; exact Nat.pow_le_pow_left (h i) _⟩

theorem Bound.max (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ max (x i) (y i) :=
  (a.add b).mono fun _ ↦ by omega

theorem Bound.bits {B : Scale Ω} (a : Bound B.m B.t x) : Bound B.m B.w x := by
  obtain ⟨d,hd,h⟩ := a
  exact ⟨d,hd,fun i ↦ (h i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (B.le i) _) _)⟩

theorem Bound.casesOn {P : Ω → Prop}
    (a : Bound (fun i : Subtype P ↦ m i.val) (fun i ↦ n i.val) (fun i ↦ x i.val))
    (b : Bound (fun i : {j // ¬ P j} ↦ m i.val) (fun i ↦ n i.val) (fun i ↦ x i.val)) :
    Bound m n x := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  refine ⟨fun j ↦ d j + e j,Primrec.nat_add.to_comp.comp hd he,fun i ↦ ?_⟩
  by_cases hi : P i
  · exact (h ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  exact (k ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))

end

def Prog {Ω : Type 1} (B : Scale Ω) (x y : Ω → Value) :=
  ∃ (p : ICode) (a : Ω → Cost), (∀ i, IExec p (x i) (a i) (y i)) ∧
    Bound B.m B.t (fun i ↦ (a i).time) ∧ Bound B.m B.w (fun i ↦ (a i).bits)


section

variable {Ω Δ : Type 1} {B : Scale Ω} {s x y : Ω → Value}

theorem Prog.congr (h : Prog B s x) (e : ∀ i, x i = y i) : Prog B s y := funext e ▸ h

theorem Prog.pull (h : Prog B s x) (f : Δ → Ω) :
    Prog (B.pull f) (fun i ↦ s (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨p,a,h,t,w⟩ := h
  exact ⟨p,fun i ↦ a (f i),fun i ↦ h (f i),t.pull f,w.pull f⟩

theorem Prog.words (h : Prog B s x) : Bound B.m B.t (fun i ↦ (x i).words) := by
  obtain ⟨_,_,h,t,_⟩ := h
  exact t.mono fun i ↦ (Seed.Euclidean.integer_sized (h i)).2.2.2.1

theorem Prog.width (h : Prog B s x) : Bound B.m B.w (fun i ↦ (x i).width) := by
  obtain ⟨_,_,h,_,w⟩ := h
  exact w.mono fun i ↦ (Seed.Euclidean.integer_sized (h i)).2.2.2.2

theorem Prog.comp (h : Prog B s x) (k : Prog B x y) : Prog B s y := by
  obtain ⟨p,a,h,t,w⟩ := h
  obtain ⟨q,b,k,u,v⟩ := k
  exact ⟨.comp p q,_,fun i ↦ .comp (h i) (k i),(t.add u).add (.const 1),w.max v⟩

theorem Prog.pair (h : Prog B s x) (k : Prog B s y) :
    Prog B s (fun i ↦ .pair (x i) (y i)) := by
  have r := h.words
  have l := k.words
  have c := ((((Bound.const 1).add r).add l).add
    ((r.add l).add (.const 1))).pow (.const 2)
  have z := h.width.max k.width
  obtain ⟨p,a,h,t,w⟩ := h
  obtain ⟨q,b,k,u,v⟩ := k
  exact ⟨.pair p q,_,fun i ↦ .pair (h i) (k i),((t.add u).add (.const 1)).add c,(w.max v).max z⟩

theorem Prog.act (ht : Bound B.m B.t (fun i ↦ (x i).words))
    (hw : Bound B.m B.w (fun i ↦ (x i).width))
    (h : Act (make (fun i ↦ (x i).words) x Small.base) y) : Prog B x y := by
  obtain ⟨p,a,he,t,e,w⟩ := h
  obtain ⟨d,k⟩ := Time.bound t
  exact ⟨p,a,he,((ht.add (.const 2)).pow (.const d)).mono k,
    (((ht.bits (B := B) |>.add hw).add (.const 2)).pow (.const e)).mono
      fun i ↦ w i (x i).width le_rfl⟩

theorem Prog.after (h : Prog B s x)
    (k : Act (make (fun i ↦ (x i).words) x Small.base) y) : Prog B s y :=
  h.comp (Prog.act h.words h.width k)

theorem Prog.fst (h : Prog B s (fun i ↦ .pair (x i) (y i))) : Prog B s x :=
  h.after (Act.arg _ rfl).fst

theorem Prog.snd (h : Prog B s (fun i ↦ .pair (x i) (y i))) : Prog B s y :=
  h.after (Act.arg _ rfl).snd

end

section

variable {Ω : Type 1} {B : Scale Ω} {s x y : Ω → Value} {n : Ω → ℕ}

theorem Prog.process {I : Ω → Center.Data} (h : Prog B s (fun i ↦ .pair (I i).input (x i)))
    (hn : ∀ i, 0 < (I i).n)
    (k : ∀ E : Env Ω, SP E (fun i ↦ (I i).input) → SP E x → SP E y) : Prog B s y := by
  apply h.after
  let z := fun i ↦ Value.pair (I i).input (x i)
  let E := make (fun i ↦ (z i).words) z Small.base
  have a : Act E z := Act.arg _ rfl
  have b : SP E z := Run.arg _
  exact Act.begin (fun _ ↦ rfl) a a.fst.snd.snd.snd.snd.snd hn (k E b.fst b.snd)

theorem Prog.call {q : ICode} {d e : ℕ → ℕ} {C r : Ω → ℕ} {P : Ω → Value → Prop}
    (h : Prog B s x) (hd : Computable d) (he : Computable e)
    (hc : Bound B.m B.t C) (hr : Bound B.m B.t r)
    (run : ∀ i, Runs q (d (B.m i)) (e (B.m i)) (r i) (x i) (P i) (C i)) :
    ∃ z, Prog B s z ∧ ∀ i, P i (z i) := by
  choose t z a _ b c v using run
  refine ⟨z,h.comp ⟨q,t,a,(hc.mul ((hr.add (.const 2)).pow hd)).mono b,?_⟩,v⟩
  exact ((hc.bits (B := B)).mul ((((hr.bits (B := B)).add h.width).add (.const 2)).pow he)).mono c

theorem Prog.branch {P : Ω → Prop} [DecidablePred P]
    (h : Prog B s (fun i ↦ .bit (decide (P i))))
    (a : Prog (B.pull (Subtype.val : Subtype P → Ω)) (fun i ↦ s i.val) (fun i ↦ y i.val))
    (b : Prog (B.pull (Subtype.val : {i // ¬P i} → Ω)) (fun i ↦ s i.val) (fun i ↦ y i.val)) :
    Prog B s y := by
  obtain ⟨p,t,h,ht,hw⟩ := h
  obtain ⟨q,u,a,at',aw⟩ := a
  obtain ⟨r,v,b,bt,bw⟩ := b
  let c := fun i ↦ if hi : P i then u ⟨i,hi⟩ else v ⟨i,hi⟩
  have ea (i : Subtype P) : c i.val = u i := dite_eq_left i.property
  have eb (i : {i // ¬P i}) : c i.val = v i := dite_eq_right i.property
  have ct : Bound B.m B.t fun i ↦ (c i).time :=
    Bound.casesOn (P := P)
      (at'.mono fun i ↦ (congrArg Cost.time (ea i)).le)
      (bt.mono fun i ↦ (congrArg Cost.time (eb i)).le)
  have cw : Bound B.m B.w fun i ↦ (c i).bits :=
    Bound.casesOn (P := P)
      (aw.mono fun i ↦ (congrArg Cost.bits (ea i)).le)
      (bw.mono fun i ↦ (congrArg Cost.bits (eb i)).le)
  refine ⟨.branch p q r,fun i ↦ (t i).join (c i),?_,(ht.add ct).add (.const 1),hw.max cw⟩
  intro i
  have k := h i
  dsimp only at k ⊢
  by_cases hi : P i
  · rw [decide_eq_true hi] at k
    rw [show c i = _ from ea ⟨i,hi⟩]
    exact .branchT k (a ⟨i,hi⟩)
  rw [decide_eq_false hi] at k
  rw [show c i = _ from eb ⟨i,hi⟩]
  exact .branchF k (b ⟨i,hi⟩)

theorem Prog.idx (h : Prog B s (fun i ↦ .idx (n i))) : Bound B.m B.t n :=
  h.words.mono fun _ ↦ Nat.le_succ _

theorem Prog.many {a : Steps n → Cost}
    (hn : Bound B.m B.t n)
    (ht : Bound (B.pull Sigma.fst).m (B.pull Sigma.fst).t (fun i ↦ (a i).time))
    (hw : Bound (B.pull Sigma.fst).m (B.pull Sigma.fst).w (fun i ↦ (a i).bits)) :
    let c := fun i ↦ Cost.many (fun j ↦ a ⟨i,j⟩)
    Bound B.m B.t (fun i ↦ (c i).time) ∧ Bound B.m B.w (fun i ↦ (c i).bits) := by
  obtain ⟨d,hd,t⟩ := ht
  obtain ⟨e,he,w⟩ := hw
  have sum : Bound B.m B.t (fun i ↦ ∑ j, (a ⟨i,j⟩).time) := by
    refine (hn.mul (((Bound.base).add (.const 2)).pow hd)).mono fun i ↦ ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin (n i) ↦ (B.t i + 2)^d (B.m i))
        (f := fun j ↦ (a ⟨i,j⟩).time) (fun j _ ↦ t ⟨i,j⟩))
  exact ⟨sum.add ((hn.add (.const 1)).pow (.const 2)),
    e,he,fun i ↦ Finset.sup_le (s := Finset.univ) (f := fun j ↦ (a ⟨i,j⟩).bits) fun j _ ↦ w ⟨i,j⟩⟩

theorem Prog.tab {f : ∀ i, Fin (n i) → Value}
    (hn : Prog B s (fun i ↦ .idx (n i)))
    (body : Prog (B.pull Sigma.fst) (fun i : Steps n ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ f i.1 i.2)) : Prog B s (fun i ↦ .vec _ (f i)) := by
  obtain ⟨p,a,run,ht,hw⟩ := body
  obtain ⟨t,w⟩ := Prog.many hn.idx ht hw
  obtain ⟨q,b,count,bt,bw⟩ := hn
  exact ⟨.tab q p,_,fun i ↦ .tab (count i) (fun j ↦ run ⟨i,j⟩),(bt.add t).add (.const 1),bw.max w⟩

theorem Prog.loop {f : Ω → ℕ → Value}
    (hn : Prog B s (fun i ↦ .idx (n i))) (init : Prog B s (fun i ↦ f i 0))
    (body : Prog (B.pull Sigma.fst) (fun i : Steps n ↦
      .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val))) (fun i ↦ f i.1 (i.2.val+1))) :
    Prog B s (fun i ↦ f i (n i)) := by
  obtain ⟨p,a,run,ht,hw⟩ := body
  obtain ⟨t,w⟩ := Prog.many hn.idx ht hw
  obtain ⟨q,b,count,bt,bw⟩ := hn
  obtain ⟨r,c,start,ct,cw⟩ := init
  exact ⟨.loop q r p,_,fun i ↦ .loop (y := f i) (count i) (start i) (fun j ↦ run ⟨i,j⟩),
    (bt.add ((ct.add t).add (.const 1))).add (.const 1),bw.max (cw.max w)⟩

end

theorem Prog.byCases {Ω : Type 1} {B : Scale Ω}
    {x : Ω → Value} {P : Ω → Prop} [DecidablePred P]
    {X : Ω → Type} {enc : ∀ i, X i → Value} {ok : ∀ i, X i → Prop}
    (h : Prog B x (fun i ↦ .bit (decide (P i))))
    (yes : ∃ y : ∀ i : Subtype P, X i.val,
      Prog (B.pull (Subtype.val : Subtype P → Ω)) (fun i ↦ x i.val)
        (fun i ↦ enc i.val (y i)) ∧ ∀ i, ok i.val (y i))
    (no : ∃ y : ∀ i : {j // ¬P j}, X i.val,
      Prog (B.pull (Subtype.val : {j // ¬P j} → Ω)) (fun i ↦ x i.val)
        (fun i ↦ enc i.val (y i)) ∧ ∀ i, ok i.val (y i)) :
    ∃ y : ∀ i, X i, Prog B x (fun i ↦ enc i (y i)) ∧ ∀ i, ok i (y i) := by
  obtain ⟨a,ha,va⟩ := yes
  obtain ⟨b,hb,vb⟩ := no
  refine ⟨fun i ↦ if hi : P i then a ⟨i,hi⟩ else b ⟨i,hi⟩,h.branch ?_ ?_,?_⟩
  · exact ha.congr fun i ↦ by simp only [dite_eq_left i.2]
  · exact hb.congr fun i ↦ by simp only [dite_eq_right i.2]
  intro i
  dsimp only
  split
  · exact va ⟨i,by assumption⟩
  exact vb ⟨i,by assumption⟩

end GroupOptimization.GroupConstrainedIP.TableProgram
