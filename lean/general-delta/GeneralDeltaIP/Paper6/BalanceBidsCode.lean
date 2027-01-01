import GeneralDeltaIP.Paper6.BalancePartCode

/-! # Encoding the balanced assignment problem and the selected witnesses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical



variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}


    {b : ∀ i, (J i).Piece} {t : ∀ i, Fin (J i).L.m} {R : ∀ i, Bids (J i)}

theorem flagCode {a : Ω → Prop} (test : SP E (fun i ↦ .bit (decide (a i)))) :
    SP E (fun i ↦ .integerVector (flagKey (a i))) := by
  have z : SP E (fun _ ↦ .integerVector (0 : ResiduePatterns.Triple)) :=
    .fixedVector fun _ ↦ (Run.zeroQ E).congr fun _ ↦ by simp
  have f : SP E (fun _ ↦ .integerVector (![1,-1,0] : ResiduePatterns.Triple)) := by
    refine Run.fixedVector fun k ↦ ?_
    fin_cases k
    · exact (Run.oneQ E).congr fun _ ↦ by simp
    · exact ((Run.zeroQ E).subQ (Run.oneQ E)).congr fun _ ↦ by simp
    exact (Run.zeroQ E).congr fun _ ↦ by simp
  refine (test.ite z f).congr fun i ↦ ?_
  unfold flagKey
  split <;> rfl

theorem pairCode : SP E (fun _ ↦ .integerMatrix (pathMatrix pairPath)) := by
  refine Run.fixedVector fun i ↦ Run.fixedVector fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    first
    | refine (Run.oneQ E).congr fun _ ↦ ?_
      simp [pairPath,pathMatrix,Terminals.pin,Gain.Reading.unit,Stable.Box.act]
      done
    | exact (Run.zeroQ E).congr fun _ ↦ by
        simp [pairPath,pathMatrix,Terminals.pin,Gain.Reading.unit,Stable.Box.act]

theorem offerCostCode (arg : SP E (fun i ↦ (J i).input))
    (x : SP E (fun i ↦ (R i).encode)) (w : SP E (fun i ↦ .idx (b i).val))
    (u : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .rat (((R i).offer (b i)).c (t i))) := by
  have table := partMenusCode arg w
  have answer := ((x.get (i := b) w).get u).snd
  have h := table.len.sumQ (x := fun i j ↦ (((J i).partMenu (b i) j).c ((R i).x (b i) (t i) j) : ℚ))
    fun _ l j ↦ (((table.pull l).get (i := fun i ↦ i.2) j).get
      (i := fun i ↦ (R i.1).x (b i.1) (t i.1) i.2)
      ((answer.pull l).get (i := fun i ↦ i.2) j)).snd.snd
  exact h.congr fun i ↦ by simp [Bids.offer,Flow.Tables.cost]

theorem offerCode (arg : SP E (fun i ↦ (J i).input)) (x : SP E (fun i ↦ (R i).encode))
    (w : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ ((R i).offer (b i)).input (J i).L.e) := by
  have row := x.get (i := b) w
  refine row.len.vec fun F l t ↦ ?_
  have entry := (row.pull l).get (i := fun i ↦ i.2) t
  have c := offerCostCode (E := F) (J := fun i ↦ J i.1) (R := fun i ↦ R i.1)
    (b := fun i ↦ b i.1) (t := fun i ↦ i.2) (arg.pull l) (x.pull l) (w.pull l) t
  refine ((flagCode entry.fst).both (t.both c)).congr fun i ↦ ?_
  simp [Bids.offer,Value.groupIndex]

theorem finalCode (arg : SP E (fun i ↦ (J i).input)) (x : SP E (fun i ↦ (R i).encode)) :
    SP E (fun i ↦ (R i).final.input) := by
  have d : SP E (fun _ ↦ .integerVector (0 : Fin 2 → ℤ)) :=
    .fixedVector fun _ ↦ (Run.zeroQ E).congr fun _ ↦ by simp
  refine arg.fst.both (arg.snd.fst.both (Run.both (P := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) ?_ d)))
  · exact x.len.vec fun _ _ _ ↦ pairCode
  exact x.len.vec fun F l b ↦ offerCode (E := F) (J := fun i ↦ J i.1) (R := fun i ↦ R i.1)
    (b := fun i ↦ i.2) (arg.pull l) (x.pull l) b

theorem joinCode {yes : Ω → Prop} {y : ∀ i, Choice (J i)}
    (arg : SP E (fun i ↦ (J i).input)) (x : SP E (fun i ↦ (R i).encode))
    (v : SP E (fun i ↦ output (R i).final.T (yes i) (y i))) :
    SP E (fun i ↦ output (J i).T (yes i) ((R i).join (y i))) := by
  refine v.fst.both (Q := fun _ _ ↦ True) ?_
  refine arg.snd.snd.fst.len.vec fun F l j ↦ ?_
  let b := fun i : Steps (fun i ↦ (J i).s) ↦ (J i.1).owner i.2
  have w := ownerCode (E := F) (J := fun i ↦ J i.1) (j := fun i ↦ i.2) (arg.pull l) j
  have t := (v.snd.pull l).get (i := b) w
  have row := (x.pull l).get (i := b) w
  exact (row.get (i := fun i ↦ y i.1 (b i)) t).snd.get (i := fun i ↦ i.2) j

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
