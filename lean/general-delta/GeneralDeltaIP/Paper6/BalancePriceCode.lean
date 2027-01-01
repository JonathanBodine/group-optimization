import GeneralDeltaIP.Paper6.BalanceFactors

/-! # Encode the padded price array and run the sign compressor once -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}

theorem cellCode {r : ∀ i, Fin ((J i).s+1)} {t : ∀ i, Fin (J i).width}
    (arg : SP E (fun i ↦ menus (J i).T (J i).L.e))
    (a : SP E (fun i ↦ .idx (r i).val)) (b : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .rat ((J i).atCell (r i) (t i))) := by
  let P := fun i ↦ (r i).val < (J i).s
  refine (a.lt arg.len).branch (C := P) ?_ ?_
  · let F := E.on P
    let l := E.on_lift P
    let j := fun i : {i // P i} ↦ (⟨(r i.1).val,i.2⟩ : Fin (J i.1).s)
    have row := (arg.pull l).get (i := j) (a.pull l)
    let Q := fun i : {i // P i} ↦ (t i.1).val < ((J i.1).T (j i)).size
    refine ((b.pull l).lt row.len).branch (C := Q) ?_ ?_
    · let e := F.on_lift Q
      let k := fun i : {i // Q i} ↦ (⟨(t i.1.1).val,i.2⟩ : Fin ((J i.1.1).T (j i.1)).size)
      have entry := (row.pull e).get (i := k) ((b.pull l).pull e)
      refine entry.snd.snd.congr fun i ↦ ?_
      rw [Task.atCell,dite_eq_left i.1.2]
      dsimp only
      rw [dite_eq_left i.2]
    refine (Run.zeroQ _).congr fun i ↦ ?_
    rw [Task.atCell,dite_eq_left i.1.2]
    change Value.rat 0 = Value.rat (↑(if h : Q i.1 then _ else (0 : ℤ)))
    rw [dite_eq_right i.2,Int.cast_zero]
  refine (Run.zeroQ _).congr fun i ↦ ?_
  rw [Task.atCell,dite_eq_right i.2,Int.cast_zero]

theorem pricesCode (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .integerVector (J i).prices) := by
  have w := widthCode arg
  have s := arg.len.add (Run.one E)
  refine (s.mul w).vector fun F l k ↦ ?_
  have a := (s.pull l).gridRow (w.pull l) k
  have b := (w.pull l).unpackVertex (s.pull l) k
  exact cellCode (E := F) (J := fun u ↦ J u.1) (r := fun u ↦ row u.2) (t := fun u ↦ col u.2)
    (arg.pull l) a b

theorem rawCode (g : ℕ) (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .integerVector ((J i).raw g)) :=
  roundCode (pricesCode arg) (cutoffCode g arg) (fun i ↦ (J i).entries_pos)
    (fun _ ↦ Nat.succ_pos _)

theorem menuCode (g : ℕ) (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ menus ((J i).menu g) (J i).L.e) := by
  have v := rawCode g arg
  have d := dilationCode (27*g) (capCode arg)
  have w := widthCode arg
  refine arg.len.vec fun F l j ↦ ?_
  have m := (arg.pull l).get (i := fun i ↦ i.2) j
  have base := m.get (i := fun i ↦ (J i.1).first i.2) (Run.zero F)
  refine m.len.vec fun G r k ↦ ?_
  have e := (m.pull r).get (i := fun i ↦ i.2) k
  let p := r.trans l
  have index : SP G (fun i ↦ .idx ((J i.1.1).idx i.1.2 i.2).val) :=
    (k.add ((w.pull p).mul (j.pull r))).congr fun i ↦ by
      simp [Task.idx,Graphic.Grid.pack,finProdFinEquiv,Nat.mul_comm]
  have value := (v.pull p).get (i := fun i ↦ (J i.1.1).idx i.1.2 i.2) index
  refine Run.both (P := fun _ _ ↦ True) ?_ (e.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  · refine e.fst.len.vector fun _ t u ↦ ?_
    exact (((e.fst.pull t).entry u).subQ (((base.fst.pull r).pull t).entry u)).congr
      fun i ↦ by simp [Task.menu,Compact.reprice,Task.first]
  exact (((d.pull p).mulQ value).congr fun i ↦ by simp [Task.menu,Compact.reprice,Task.scale])

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
