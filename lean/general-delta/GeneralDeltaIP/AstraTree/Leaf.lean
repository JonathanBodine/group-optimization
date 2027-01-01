import GeneralDeltaIP.AstraTree.PanelCode

/-! # The leaf algorithm, with simultaneous calls over all readings and labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

open GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Panel

/-- The universe-polymorphic batching construction used in Paper.S6.SumBox. -/
theorem batch {Ω : Type*} {E : Env Ω} {x : Ω → Value} {n : Ω → ℕ}
    {p : ∀ i, Fin (n i) → Value → Prop}
    (arg : Act E x) (count : Act E (fun i ↦ .idx (n i)))
    (body : ∀ D : Env (Steps n), Act D (fun i ↦ x i.1) →
      Act D (fun i ↦ .idx i.2.val) → Computes D (fun i ↦ p i.1 i.2)) :
    ∃ y : ∀ i, Fin (n i) → Value, Act E (fun i ↦ .vec (n i) (y i)) ∧
      ∀ i j, p i j (y i j) := by
  let src := fun i : Steps n ↦ Value.pair (E.src i.1) (.idx i.2.val)
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    ((indexBound count).pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) := ⟨fun _ ↦ silent,fun i ↦ E.N i.1,src,fun i ↦ E.pre i.1,
    ((E.words.pull Sigma.fst).add hi).add (.const 1),(E.width.pull Sigma.fst).max (.const 0)⟩
  have h : Act D src := Act.arg _ rfl
  have hx : Act D (fun i ↦ x i.1) := by
    obtain ⟨_,first⟩ := h.fst
    obtain ⟨q,t,e,tt,wt⟩ := arg
    exact ⟨_,first.comp (q := q)
      ⟨fun i ↦ t i.1, fun i ↦ e i.1, tt.pull Sigma.fst, wt.pull Sigma.fst⟩⟩
  obtain ⟨y,⟨q,b⟩,ok⟩ := body D hx h.snd
  have hn := indexBound count
  obtain ⟨a,s,hs,st,sw⟩ := count
  obtain ⟨t,he,ht,hw⟩ := b
  have mt := (Small.sum (f := fun u i ↦ (t ⟨u,i⟩).time) ht hn).add
    ((hn.add (.const 1)).pow 2)
  have mw := Small.sup (f := fun u i ↦ (t ⟨u,i⟩).bits) hw
  exact ⟨fun i j ↦ y ⟨i,j⟩,⟨.tab a q,fun u ↦ (s u).join (.many fun i ↦ t ⟨u,i⟩),
    fun u ↦ .tab (hs u) fun i ↦ he ⟨u,i⟩,(st.add mt).add (.const 1),sw.max mw⟩,
    fun i j ↦ ok ⟨i,j⟩⟩

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {M : ∀ i, (U i).Side}
  {x y : ∀ i, (U i).X} {X Y Z : ∀ i, (U i).Table} {P : ∀ i, (U i).Pool}

variable {D k g : ℕ} {W m : Ω → ℕ} {F : ∀ i, (U i).Panel (M i) D}
  {R : ∀ i, Mat ℤ (m i) (U i).N}

theorem outCode {n : Ω → ℕ} {v : ∀ i, Answer (n i)}
    (hn : SP E (fun i ↦ .idx (n i))) (a : SP E (fun i ↦ .ipAnswer (v i)))
    (ok : ∀ i, v i = .infeasible ∨ ∃ x, v i = .optimal x) :
    SP E (fun i ↦ .pair (.bit (decide (v i ≠ .infeasible))) (.integerVector (out (v i)))) := by
  have tagged : SP E (fun i ↦ .pair (.bit (decide (v i ≠ .infeasible)))
      (if v i ≠ .infeasible then .pair (.bit false) (.integerVector (out (v i))) else .bit false)) :=
    a.congr fun i ↦ by
      rcases ok i with e|⟨x,e⟩ <;> simp [e,out,Value.ipAnswer]
  refine tagged.fst.both (Q := fun _ _ ↦ True) ?_
  apply tagged.fst.branchOn
  · intro D l
    have v : SP D (fun i ↦ .pair (.bit false) (.integerVector (out (v i.1)))) :=
      (tagged.snd.pull l).congr fun i ↦ ite_eq_left i.2
    exact v.snd
  intro D l
  refine (hn.pull l).vector fun K _ _ ↦ (Run.zeroQ K).congr fun i ↦ ?_
  simp [not_not.mp i.1.property,out]

theorem repliesCode (a : SP E (fun i ↦ (U i).I.input))
    (w : SP E (fun i ↦ .idx (W i))) {v : ∀ i, Index (U i) D k (W i) → Answer (U i).N}
    (z : SP E (fun i ↦ .vec (trials (U i) D k (W i)) fun j ↦ .ipAnswer (v i j)))
    (ok : ∀ i j, v i j = .infeasible ∨ ∃ x, v i j = .optimal x) :
    SP E (fun i ↦ (pool (v i)).code) := by
  refine z.len.vec fun E' l j ↦ ?_
  have q := outCode (E := E') (v := fun i ↦ v i.1 i.2) (a.snd.snd.snd.fst.fst.len.pull l)
    ((z.pull l).get (i := fun i ↦ i.2) j) (fun i ↦ ok i.1 i.2)
  have r := indexCode (E := E') (D := D) (k := k) (U := fun i ↦ U i.1) (W := fun i ↦ W i.1)
    (j := fun i ↦ i.2) (a.pull l) (w.pull l) j
  exact (q.fst.iff (B := fun i ↦ (pool (v i.1)).live i.2) fun _ ↦ Iff.rfl).both (q.snd.both r)

theorem dispatch (pos : 1 ≤ D) (gpos : 1 ≤ g)
    (a : Act E (fun i ↦ (U i).src)) (h : Act E (fun i ↦ .mask (M i)))
    (hp : ∀ i, (U i).Leaf (M i) D k) (f : Act E (fun i ↦ .integerMatrix (F i).A))
    (w : Act E (fun i ↦ .idx (W i))) (hg : ∀ i, (U i).I.L.m ≤ g)
    {j : ∀ i, Panel.Index (U i) D k (W i)} (r : Act E (fun i ↦ .idx (j i).val)) :
    Computes E fun i z ↦ ∃ x, z = .ipAnswer x ∧ ((F i).query (hp i) (j i)).problem.Correct x := by
  have b := mapAct a.fst.fst (a.pair (h.pair (f.pair (w.pair r)))) fun T t ↦
    queryCode (U := U) (F := F) (j := j) t.fst t.snd.fst hp t.snd.snd.fst
      t.snd.snd.snd.fst t.snd.snd.snd.snd
  have n := indexBound h.len
  have t : Time E.N (fun i ↦ ((F i).query (hp i) (j i)).size) :=
    (((n.add (.const k)).add n).add (.const g)).mono fun i ↦
      ((F i).querySize (hp i) (j i)).trans (Nat.add_le_add le_rfl (hg i))
  have good (i) := (F i).ready (hp i) (j i) (hg i)
  obtain ⟨c,near⟩ := boundedDistance D pos
  exact Local.run (K := fun i ↦ (F i).query (hp i) (j i))
    (Pricing.binarySolver D g pos gpos c).narrow a.fst.fst b t good fun i ↦ near _ (good i).cap

theorem leaf (pos : 1 ≤ D) (gpos : 1 ≤ g)
    (a : Act E (fun i ↦ (U i).src)) (h : Act E (fun i ↦ .mask (M i)))
    (hp : ∀ i, (U i).Leaf (M i) D k)
    (w : Act E (fun i ↦ .idx (W i))) (width : ∀ i, Width (M i) (U i).l (U i).u (W i))
    (hg : ∀ i, (U i).I.L.m ≤ g) :
    Computes E fun i z ↦ ∃ T : (U i).Table, z = T.code ∧ (U i).Good (M i) T := by
  obtain ⟨F,f⟩ := build (U := U) a.fst h pos hp
  have count := mapAct a.fst.fst (a.fst.pair w) fun _ t ↦ trialsCode (U := U) D k t.fst t.snd
  let args := a.pair (h.pair (f.pair w))
  obtain ⟨ys,o,ok⟩ := batch (p := fun i j v ↦ ∃ x, v = .ipAnswer x ∧
    ((F i).query (hp i) j).problem.Correct x) args count fun T b r ↦
      dispatch (E := T) (U := fun i ↦ U i.1) (F := fun i ↦ F i.1) (j := fun i ↦ i.2)
        pos gpos b.fst b.snd.fst (fun i ↦ hp i.1) b.snd.snd.fst b.snd.snd.snd
        (fun i ↦ hg i.1) r
  choose v eq valid using ok
  have code : Act E (fun i ↦ .vec (trials (U i) D k (W i)) fun j ↦ .ipAnswer (v i j)) :=
    actCongr o fun i ↦ congrArg _ (funext (eq i))
  have c := mapAct a.fst.fst (a.fst.pair (w.pair code)) fun _ t ↦
    repliesCode (U := U) (v := v) t.fst t.snd.fst t.snd.snd fun i j ↦ (F i).finite (hp i) j (valid i j)
  have best (i) := Panel.sound (F := F i) (hp i) (width i) (valid i)
  have table := mapAct a.fst.fst (a.fst.pair c) fun _ t ↦
    tableCode (U := U) (P := fun i ↦ pool (v i)) t.fst t.snd (fun i ↦ (best i).labels)
  exact ⟨_,table,fun i ↦ ⟨_,rfl,(pool (v i)).best (best i)⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
