import GeneralDeltaIP.FlowPartition.Code

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}

theorem menuCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ menus (D i).menu e) := by
  refine data.fst.snd.len.vec fun F l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have mask := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ D i.1)
    (j := fun i ↦ i.2) (data.pull l) (a.pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ ((D i.1).allow i.2).card) (fun _ ↦ rfl)
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have key := (a.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have owns := (a.snd.fst.pull l).mem (i := fun i ↦ i.2) j
  have old := (row.get (i := fun i ↦ (D i.1).w i.2) key).fst
  refine ix.len.vec fun H h k ↦ ?_
  have raw := (ix.pull h).get (i := fun i ↦ i.2) k
  have val := (row.pull h).get (i := fun i ↦ (D i.1.1).read i.1.2 i.2) raw
  have on := owns.pull h
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine val.fst.len.vector fun _ u t ↦ ?_
    exact (((val.fst.pull u).entry t).subQ ((old.pull (u.trans h)).entry t)).congr
      fun _ ↦ by simp [Side.menu]
  refine ((on.ite val.snd.fst (Run.const H (e.symm 0).val)).both
    (on.ite val.snd.snd (Run.zeroQ H))).congr fun i ↦ ?_
  simp only [Side.menu]
  split <;> simp [Value.groupIndex,Side.read]

omit [AddCommGroup G] in
theorem totalCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (K i).keys (w i))) :
    SP E (fun i ↦ .integerVector (total (K i).A (K i).T (w i))) := by
  refine data.snd.snd.fst.fst.snd.len.vector fun _ l v ↦ ?_
  simp only [total,Finset.sum_apply,Int.cast_sum]
  refine (data.fst.snd.len.pull l).sumQ fun _ h j ↦ ?_
  have path := (data.fst.fst.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have menu := (data.fst.snd.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have key := (a.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have row := (menu.get (i := fun i ↦ w i.1.1 i.2) key).fst
  simp only [emit,Finset.sum_apply,Int.cast_sum]
  refine row.len.sumQ fun _ u k ↦ ?_
  have coeff := (row.pull u).entry k
  have val := ((path.pull u).get (i := fun i ↦ i.2) k).entry (v.pull (u.trans h))
  exact (coeff.mulQ val).congr fun _ ↦ by simp [pathMatrix]

omit [AddCommGroup G] in
theorem demandCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ .integerVector (D i).demand) := by
  have old := totalCode (w := fun i ↦ (K i).x) data data.snd.fst
  have new := totalCode (w := fun i ↦ (D i).w) data a.snd.snd
  refine old.len.vector fun F l v ↦ ?_
  have yes := (a.fst.pull l).mem (i := fun i ↦ i.2) v
  exact (yes.ite (((old.pull l).entry v).subQ ((new.pull l).entry v))
    (Run.zeroQ F)).congr fun i ↦ by simp only [Side.demand,Side.delta];split <;> simp

theorem joinCode {x : ∀ i, Pick (D i).menu} {y : ∀ i, Pick (D i).other.menu}
    (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info))
    (left : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (x i j).val))
    (right : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (y i j).val)) :
    SP E (fun i ↦ (K i).keys ((D i).join (x i) (y i))) := by
  refine left.len.vec fun F l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have mask := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ D i.1)
    (j := fun i ↦ i.2) (data.pull l) (a.pull l) j
  have more := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ (D i.1).other)
    (j := fun i ↦ i.2) (data.pull l) ((otherCode a).pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ ((D i.1).allow i.2).card) (fun _ ↦ rfl)
  have iy := more.orderedIndices (r := fun i ↦ ((D i.1).other.allow i.2).card) (fun _ ↦ rfl)
  have xx := ix.get (i := fun i ↦ x i.1 i.2) ((left.pull l).get (i := fun i ↦ i.2) j)
  have yy := iy.get (i := fun i ↦ y i.1 i.2) ((right.pull l).get (i := fun i ↦ i.2) j)
  exact (((a.snd.fst.pull l).mem (i := fun i ↦ i.2) j).ite xx yy).congr
    fun i ↦ by unfold Side.join;split <;> rfl

end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
