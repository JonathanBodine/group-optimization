import GeneralDeltaIP.AstraTree.Plan

/-! # Choosing and executing an inexpensive join -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {P : ∀ i, Plan (U i).N}
  {s : ∀ i, (P i).State (J := U i)} {j : ∀ i, (P i).Slot}
  {D k g : ℕ} {W B r : Ω → ℕ}

def cell {n : ℕ} (Q : Plan n) (i : Q.Slot) :=
  Value.pair (.mask (Q.set i)) (.pair (.bit (decide (Q.set i = univ)))
    (.pair (.idx (Q.a i).val) (.pair (.idx (Q.b i).val) (.idx (Q.c i).val))))

def code {n : ℕ} (Q : Plan n) :=
  Value.pair (.mask Q.tip) (.vec Q.t Q.cell)

def State.code {J : Box} {Q : Plan J.N} (s : Q.State (J := J)) :=
  Value.pair (.mask s.active) (.vec Q.t fun i ↦ (s.table i).code)

theorem goalCode (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code)) :
    SP E (fun i ↦ .bit (decide ((P i).Goal (s i).active))) := by
  refine (a.snd.len.any (R := fun i j ↦ j ∈ (s i).active ∧ (P i).set j = univ)
    ?_).iff fun _ ↦ Iff.rfl
  intro _ l v
  exact ((b.fst.pull l).mem v).conj (((a.snd.pull l).get (i := fun i ↦ i.2) v).snd.fst)

theorem readyCode (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).Ready (s i).active (j i)))) := by
  have d := (a.snd.get (i := j) t).snd.snd
  exact ((b.fst.mem t).neg.conj ((b.fst.mem d.fst).conj
    ((b.fst.mem d.snd.fst).conj (b.fst.mem d.snd.snd)))).iff fun _ ↦ Iff.rfl

theorem costCode (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx ((s i).cost (j i))) := by
  have d := (a.snd.get (i := j) t).snd.snd
  have x := b.snd.get (i := fun i ↦ (P i).a (j i)) d.fst
  have y := b.snd.get (i := fun i ↦ (P i).b (j i)) d.snd.fst
  have z := b.snd.get (i := fun i ↦ (P i).c (j i)) d.snd.snd
  exact (x.len.add y.len).add z.len

theorem chooseCode (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((s i).pickable (j i)))) := by
  have m := costCode (U := U) (P := P) (s := s) (j := j) a b t
  refine ((goalCode (U := U) (P := P) (s := s) a b).neg.conj
    ((readyCode (U := U) (P := P) (s := s) (j := j) a b t).conj
    (a.snd.len.all (R := fun i v ↦ (P i).Ready (s i).active v →
      (s i).cost (j i) ≤ (s i).cost v) ?_))).iff fun _ ↦ Iff.rfl
  intro V l v
  have ok := readyCode (E := V) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
    (s := fun i ↦ s i.1) (j := fun i ↦ i.2) (a.pull l) (b.pull l) v
  have price := costCode (E := V) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
    (s := fun i ↦ s i.1) (j := fun i ↦ i.2) (a.pull l) (b.pull l) v
  exact ok.imp ((m.pull l).le price)

theorem appendCode (u : SP E (fun i ↦ (U i).I.input))
    (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (t : SP E (fun i ↦ .idx (j i).val)) (p : ∀ i, (s i).Inv D k g (W i) (B i) (r i))
    (q : ∀ i, (s i).pickable (j i)) :
    SP E (fun i ↦ ((s i).append (j i)).code) := by
  have f := a.snd.get (i := j) t
  have d := f.snd.snd
  have x := b.snd.get (i := fun i ↦ (P i).a (j i)) d.fst
  have y := b.snd.get (i := fun i ↦ (P i).b (j i)) d.snd.fst
  have z := b.snd.get (i := fun i ↦ (P i).c (j i)) d.snd.snd
  have prod := mergeCode (U := U)
    (X := fun i ↦ (s i).table ((P i).a (j i))) (Y := fun i ↦ (s i).table ((P i).b (j i)))
    (Z := fun i ↦ (s i).table ((P i).c (j i))) u f.fst x y z
    (fun i ↦ ((p i).good _ (q i).2.1.2.1).labels)
    (fun i ↦ ((p i).good _ (q i).2.1.2.2.1).labels)
    (fun i ↦ ((p i).good _ (q i).2.1.2.2.2).labels)
  refine (b.fst.insert (i := j) t).both (a.snd.len.vec fun V l v ↦ ?_)
  have old := (b.snd.pull l).get (i := fun i ↦ i.2) v
  refine ((v.eqFin (j := fun i ↦ j i.1) (t.pull l)).ite (prod.pull l) old).congr fun i ↦ ?_
  by_cases e : i.2 = j i.1 <;> simp [e,State.append]

theorem stepCode (u : SP E (fun i ↦ (U i).I.input))
    (a : SP E (fun i ↦ (P i).code)) (b : SP E (fun i ↦ (s i).code))
    (p : ∀ i, (s i).Inv D k g (W i) (B i) (r i)) :
    SP E (fun i ↦ (s i).next.code) := by
  have c := a.snd.len.any (R := fun i ↦ (s i).pickable) fun V l t ↦
    chooseCode (E := V) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
      (s := fun i ↦ s i.1) (j := fun i ↦ i.2) (a.pull l) (b.pull l) t
  apply c.branchOn
  · intro V l
    have j := (a.snd.len.pull l).selectIndex (R := fun i ↦ (s i.1).pickable)
      (fun i ↦ i.2) fun T h t ↦ chooseCode (E := T) (U := fun i ↦ U i.1.1)
      (P := fun i ↦ P i.1.1) (s := fun i ↦ s i.1.1) (j := fun i ↦ i.2)
      ((a.pull l).pull h) ((b.pull l).pull h) t
    exact (appendCode (E := V) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
      (s := fun i ↦ s i.1) (j := fun i ↦ Machine.pick i.2)
      (u.pull l) (a.pull l) (b.pull l) j (fun i ↦ p i.1) (fun i ↦ Machine.pick_spec i.2)).congr
        fun i ↦ by rw [State.next,dif_pos i.2]
  intro V l
  exact (b.pull l).congr fun i ↦ by rw [State.next,dif_neg i.2]

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan
