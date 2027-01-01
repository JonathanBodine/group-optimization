import GeneralDeltaIP.AstraTree.Step

/-! # Initialization and extraction of the prescribed label at a completed slot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {P : ∀ i, Plan (U i).N}
  {s : ∀ i, (P i).State (J := U i)} {j : ∀ i, (P i).Slot}
  {D k g : ℕ} {W B r : Ω → ℕ}

variable {J : Box}

def answer : Option J.X → Value
  | none => .pair (.bit false) (.bit false)
  | some x => .pair (.bit true) (.integerVector x)

def read (T : J.Table) : Option J.X :=
  if h : ∃ i, (T.row i).label = J.I.L.r then some (T.row (Machine.pick h)).x else none

theorem read_ok {T : J.Table} (h : J.Good univ T) : J.Solved (read T) := by
  unfold read
  split_ifs with e
  · exact result_some h _ (Machine.pick_spec e)
  exact result_none h (not_exists.mp e)

theorem tagCode {T : ∀ i, (U i).Table} (a : SP E (fun i ↦ (U i).I.input))
    (t : SP E (fun i ↦ (T i).code)) {j : ∀ i, Fin (T i).len}
    (v : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (((T i).row (j i)).label = (U i).I.L.r))) :=
  (t.get (i := j) v).snd.elementEq a.snd.fst.snd.snd

theorem readCode {T : ∀ i, (U i).Table} (a : SP E (fun i ↦ (U i).I.input))
    (t : SP E (fun i ↦ (T i).code)) : SP E (fun i ↦ answer (J := U i) (read (T i))) := by
  have c := t.len.any (R := fun i j ↦ ((T i).row j).label = (U i).I.L.r) fun V l v ↦
    tagCode (E := V) (U := fun i ↦ U i.1) (T := fun i ↦ T i.1)
      (j := fun i ↦ i.2) (a.pull l) (t.pull l) v
  apply c.branchOn
  · intro V l
    have q := (t.len.pull l).selectIndex
      (R := fun i j ↦ ((T i.1).row j).label = (U i.1).I.L.r) (fun i ↦ i.2) fun D f v ↦
      tagCode (E := D) (U := fun i ↦ U i.1.1) (T := fun i ↦ T i.1.1)
        (j := fun i ↦ i.2) ((a.pull l).pull f) ((t.pull l).pull f) v
    exact ((Run.yes V).both ((t.pull l).get (i := fun i ↦ Machine.pick i.2) q).fst).congr
      fun i ↦ by rw [read,dite_eq_left i.2]; rfl
  intro V _
  exact ((Run.no V).both (Run.no V)).congr fun i ↦ by rw [read,dite_eq_right i.2]; rfl

theorem getCode (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (done : ∀ i, (P i).Goal (s i).active) :
    SP E (fun i ↦ ((s i).table (Machine.pick (done i))).code) := by
  refine b.snd.get (i := fun i ↦ Machine.pick (done i)) (a.snd.len.selectIndex
    (R := fun i j ↦ j ∈ (s i).active ∧ (P i).set j = univ) done ?_)
  intro V l j
  exact ((b.fst.pull l).mem j).conj (((a.snd.pull l).get (i := fun i ↦ i.2) j).snd.fst)

def blank (J : Box) : J.Table := ⟨0,fun i ↦ Fin.elim0 i⟩

def atStart (Q : Plan J.N) (v : Q.Slot) (z : Value) :=
  ∃ T : J.Table, z = T.code ∧ (v ∈ Q.tip → J.Good (Q.set v) T) ∧ (v ∉ Q.tip → T.len = 0)

theorem initial (gpos : 1 ≤ g) (a : Act E (fun i ↦ (U i).src))
    (h : Act E (fun i ↦ (P i).code)) (w : Act E (fun i ↦ .idx (W i)))
    (v : ∀ i, (P i).Valid (J := U i) D k g (W i) (B i)) (pos : 1 ≤ D) :
    ∃ s : ∀ i, (P i).State (J := U i), Act E (fun i ↦ (s i).code) ∧
      ∀ i, (s i).Inv D k g (W i) (B i) 0 := by
  let p := fun i ↦ atStart (J := U i) (P i)
  obtain ⟨z,hz,ok⟩ := batch (p := p) (a.pair (h.pair w)) h.snd.len (by
    intro T x y
    let R := fun j : Steps (fun i ↦ (P i).t) ↦ j.2 ∈ (P j.1).tip
    have test : Act T (fun j ↦ .bit (decide (R j))) :=
      mapAct x.fst.fst.fst (x.snd.fst.fst.pair y) fun _ r ↦
        r.fst.mem (i := fun j ↦ j.2) r.snd
    refine branchAct (C := R) test ?_ ?_
    · have m : Act T (fun j ↦ .mask ((P j.1).set j.2)) :=
        mapAct x.fst.fst.fst (x.snd.fst.snd.pair y) fun _ r ↦
          (r.fst.get (i := fun j ↦ j.2) r.snd).fst
      obtain ⟨_,run,hit⟩ := leaf (E := T.on R) (U := fun j ↦ U j.1.1)
        (M := fun j ↦ (P j.1.1).set j.1.2) pos gpos (actOn x.fst R) (actOn m R)
        (fun j ↦ (v j.1.1).leaves _ j.2) (actOn x.snd.snd R)
        (fun j ↦ (v j.1.1).local_width _) (fun j ↦ (v j.1.1).size)
      exact ⟨_,run,fun j ↦ by
        obtain ⟨T,e,t⟩ := hit j
        exact ⟨T,e,fun _ ↦ t,fun bad ↦ (bad j.2).elim⟩⟩
    have emp : Act T (fun j ↦ (blank (U j.1)).code) :=
      mapAct x.fst.fst.fst y fun V _ ↦ (Run.zero V).vec (fun K _ _ ↦
        (Run.no K).congr fun j ↦ Fin.elim0 j.2)
    exact ⟨_,actOn emp (fun i ↦ ¬ R i),fun j ↦
      ⟨blank _,rfl,fun bad ↦ (j.2 bad).elim,fun _ ↦ rfl⟩⟩)
  choose Y e good wait using ok
  let init := fun i ↦ State.mk (J := U i) (P := P i) (P i).tip (Y i)
  exact ⟨init,h.fst.pair (actCongr hz fun i ↦ congrArg _ (funext (e i))),
    fun i ↦ State.first (v i) rfl (good i) (wait i)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan
