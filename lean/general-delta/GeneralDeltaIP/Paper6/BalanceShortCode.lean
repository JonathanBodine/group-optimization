import GeneralDeltaIP.Paper6.BalancePriceCode

/-! # Recentring in the arithmetic machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}

theorem baseCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ .integerVector (total (J i).A (J i).T (J i).first)) := by
  have p := arg.snd.snd.fst
  have m := arg.snd.snd.snd.fst
  refine arg.snd.snd.snd.snd.len.vector fun _ l v ↦ ?_
  simp only [Flow.Tables.total,Finset.sum_apply,Int.cast_sum]
  refine (m.len.pull l).sumQ fun F h j ↦ ?_
  have path := (p.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have menu := (m.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have row := (menu.get (i := fun i ↦ (J i.1.1).first i.2) (Run.zero F)).fst
  simp only [emit,Finset.sum_apply,Int.cast_sum]
  refine row.len.sumQ fun _ u k ↦ ?_
  have coeff := (row.pull u).entry k
  have val := ((path.pull u).get (i := fun i ↦ i.2) k).entry (v.pull (u.trans h))
  exact (coeff.mulQ val).congr fun _ ↦ by simp [pathMatrix]

theorem shiftedCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ .integerVector (J i).shifted) := by
  have m := arg.snd.snd.snd.fst
  have d := arg.snd.snd.snd.snd
  have r : SP E (fun i ↦ .rat ((J i).radius : ℚ)) :=
    ((m.len.mul ((Run.const E 3).mul (widthCode m))).add (Run.one E)).castQ
  have f := baseCode arg
  refine d.len.vector fun _ l j ↦ ?_
  have u := ((d.pull l).entry j).subQ ((f.pull l).entry j)
  exact ((r.pull l).negQ.maxQ (u.minQ (r.pull l))).congr
    fun _ ↦ by simp [Task.shifted,Task.clip]

theorem shortCode (g : ℕ) (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ ((J i).short g).input) :=
  arg.fst.both (arg.snd.fst.both (arg.snd.snd.fst.both
    ((menuCode g arg.snd.snd.snd.fst).both (shiftedCode arg))))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
