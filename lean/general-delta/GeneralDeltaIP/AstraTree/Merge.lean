import GeneralDeltaIP.AstraTree.Equations

/-! # Implementation of the interface table merge on the rational machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {M : ∀ i, (U i).Side}
  {x y : ∀ i, (U i).X} {X Y Z : ∀ i, (U i).Table} {P : ∀ i, (U i).Pool}

def Pool.test (P : J.Pool) (i j : Fin P.len) :=
  P.live i → P.live j → J.key (P.point i) (P.point j) →
    P.price j < P.price i ∨ (P.price j = P.price i ∧ i ≤ j)

theorem Pool.win_iff (P : J.Pool) (i) :
    P.wins i ↔ P.live i ∧ ∀ j, P.test i j := by
  exact ⟨fun h ↦ ⟨h.1,fun j _ ↦ h.2 j⟩,fun h ↦ ⟨h.1,fun j ↦ h.2 j h.1⟩⟩

def Pool.Labels (P : J.Pool) : Prop := ∀ i, P.live i → (P.atRow i).label = J.tag (P.point i)

theorem sale (a : SP E (fun i ↦ (U i).I.input))
    (z : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .rat ((U i).price (x i))) :=
  a.snd.snd.snd.snd.snd.snd.dotZ z

theorem testCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ (P i).code))
    (hp : ∀ i, (P i).Labels) {u v : ∀ i, Fin (P i).len}
    (j : SP E (fun i ↦ .idx (u i).val)) (k : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).test (u i) (v i)))) := by
  have s := h.get (i := u) j
  have t := h.get (i := v) k
  have same := keyCode (U := U) (v := fun i ↦ (P i).atRow (u i))
    (w := fun i ↦ (P i).atRow (v i)) a s.snd t.snd
  have x := sale (U := U) a s.snd.fst
  have y := sale (U := U) a t.snd.fst
  refine (s.fst.imp (t.fst.imp (same.imp
    ((y.ltQ x).disj ((y.eqQ x).conj (j.le k)))))).iff fun i ↦ ?_
  unfold Pool.test
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro hj
  simp only [hp i _ hi,hp i _ hj,Int.cast_lt,Int.cast_inj]
  exact Iff.rfl

theorem winCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ (P i).code))
    (hp : ∀ i, (P i).Labels) {u : ∀ i, Fin (P i).len}
    (j : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).wins (u i)))) := by
  have s := h.get (i := u) j
  refine (s.fst.conj (h.len.all (R := fun i ↦ (P i).test (u i)) ?_)).iff fun i ↦
    ((P i).win_iff (u i)).symm
  intro D l k
  exact testCode (E := D) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
    (u := fun i ↦ u i.1) (v := fun i ↦ i.2) (a.pull l) (h.pull l) (fun i ↦ hp i.1) (j.pull l) k

theorem tableCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ (P i).code))
    (hp : ∀ i, (P i).Labels) : SP E (fun i ↦ (P i).table.code) := by
  have mask : SP E (fun i ↦ .mask (P i).keep) := by
    refine h.len.mask fun D l j ↦ ?_
    exact (winCode (E := D) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1) (u := fun i ↦ i.2)
      (a.pull l) (h.pull l) (fun i ↦ hp i.1) j).iff fun i ↦ by simp [Pool.keep]
  have ids := mask.orderedIndices (r := fun i ↦ (P i).keep.card) fun _ ↦ rfl
  refine mask.card.vec fun _ l j ↦ ?_
  exact ((h.pull l).get (i := fun i ↦ (P i.1).keep.orderEmbOfFin rfl i.2)
    ((ids.pull l).get (i := fun i ↦ i.2) j)).snd

theorem trioCode (a : SP E (fun i ↦ (U i).I.input))
    {x y z : ∀ i, (U i).Entry} (hx : SP E (fun i ↦ (x i).code))
    (hy : SP E (fun i ↦ (y i).code)) (hz : SP E (fun i ↦ (z i).code)) :
    SP E (fun i ↦ (trio (x i) (y i) (z i)).code) := by
  have t := a.snd.fst.labellingGroup
  exact ((hx.fst.addHeights hy.fst).addHeights hz.fst).both
    (t.plus (t.plus hx.snd hy.snd) hz.snd)

theorem crossCode (a : SP E (fun i ↦ (U i).I.input)) (s : SP E (fun i ↦ .mask (M i)))
    (p : SP E (fun i ↦ (X i).code)) (q : SP E (fun i ↦ (Y i).code))
    (r : SP E (fun i ↦ (Z i).code)) :
    SP E (fun i ↦ (cross (M i) (X i) (Y i) (Z i)).code) := by
  have d := p.len.mul q.len
  refine (d.mul r.len).vec fun D l j ↦ ?_
  have jk := (d.pull l).gridRow (r.len.pull l) j
  have f := (p.len.pull l).gridRow (q.len.pull l) jk
  have g := (q.len.pull l).unpackVertex (p.len.pull l) jk
  have k := (r.len.pull l).unpackVertex (d.pull l) j
  let v := fun i : Steps (fun i ↦ (X i).len * (Y i).len * (Z i).len) ↦
    triples (X i.1) (Y i.1) (Z i.1) i.2
  have u := trioCode (E := D) (U := fun i ↦ U i.1)
    (x := fun i ↦ (X i.1).row (v i).1.1) (y := fun i ↦ (Y i.1).row (v i).1.2)
    (z := fun i ↦ (Z i.1).row (v i).2) (a.pull l)
    ((p.pull l).get (i := fun i ↦ (v i).1.1) f)
    ((q.pull l).get (i := fun i ↦ (v i).1.2) g)
    ((r.pull l).get (i := fun i ↦ (v i).2) k)
  exact (affCode (E := D) (U := fun i ↦ U i.1) (a.pull l) (s.pull l) u.fst).both u

theorem mergeCode (a : SP E (fun i ↦ (U i).I.input)) (s : SP E (fun i ↦ .mask (M i)))
    (p : SP E (fun i ↦ (X i).code)) (q : SP E (fun i ↦ (Y i).code))
    (r : SP E (fun i ↦ (Z i).code))
    (xp : ∀ i j, ((X i).row j).label = (U i).tag ((X i).row j).x)
    (yp : ∀ i j, ((Y i).row j).label = (U i).tag ((Y i).row j).x)
    (zp : ∀ i j, ((Z i).row j).label = (U i).tag ((Z i).row j).x) :
    SP E (fun i ↦ (cross (M i) (X i) (Y i) (Z i)).table.code) := by
  refine tableCode (U := U) (P := fun i ↦ cross (M i) (X i) (Y i) (Z i)) a
    (crossCode (U := U) (X := X) (Y := Y) (Z := Z) a s p q r) ?_
  intro i j _
  simp [Pool.point,cross,trio,xp,yp,zp,tag_add]

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
