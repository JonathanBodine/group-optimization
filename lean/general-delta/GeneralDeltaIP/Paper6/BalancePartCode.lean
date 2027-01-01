import GeneralDeltaIP.Paper6.BalanceSiteCode

/-! # Tabulating padded component instances with arbitrary targets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical



variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}


    {b : ∀ i, (J i).Piece} {t : ∀ i, Fin (J i).L.m}

theorem zeroIndexCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ .groupIndex (J i).L.e 0) := by
  have h := arg.snd.fst.fst
  have ex (i) : ∃ k, (J i).L.e k = 0 := ⟨_,(J i).L.e.apply_symm_apply 0⟩
  refine (h.len.selectIndex (R := fun i k ↦ (J i).L.e k = 0) ex ?_).congr fun i ↦ ?_
  · intro F l a
    have x := ((h.pull l).get (i := fun i ↦ i.2) a).get (i := fun i ↦ i.2) a
    refine (x.eqFin (j := fun i ↦ i.2) a).iff fun i ↦ ?_
    rw [Equiv.symm_apply_eq]
    simp
  exact congrArg (fun k ↦ Value.idx k.val) ((J i).L.e.eq_symm_apply.mpr (pick_spec (ex i)))

theorem dummyCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (dummy (J i).L.G).input (J i).L.e) := by
  have z : SP E (fun _ ↦ .rat ((0 : ℤ) : ℚ)) := (Run.zeroQ E).congr fun _ ↦ by simp
  refine Run.fixedVector fun _ ↦ (Run.fixedVector (E := E) ?_).both ((zeroIndexCode arg).both z)
  exact fun _ ↦ z

theorem partPathsCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ paths ((J i).partPath (b i))) := by
  have A := arg.snd.snd.fst
  have n := arg.snd.snd.snd.snd.len
  refine A.len.vec fun F l j ↦ ?_
  have test := ownsCode (E := F) (J := fun i ↦ J i.1) (j := fun i ↦ i.2)
    (b := fun i ↦ b i.1) (arg.pull l) (w.pull l) j
  have z : SP F (fun i ↦ .integerMatrix (pathMatrix (t := (J i.1).n) (fun _ ↦ none))) := by
    refine Run.fixedVector fun _ ↦ (n.pull l).vector ?_
    exact fun G _ _ ↦ (Run.zeroQ G).congr fun i ↦ by simp [pathMatrix,Terminals.pin]
  refine (test.ite ((A.pull l).get (i := fun i ↦ i.2) j) z).congr fun i ↦ ?_
  unfold Task.partPath
  split <;> rfl

theorem partMenusCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ menus ((J i).partMenu (b i)) (J i).L.e) := by
  have T := arg.snd.snd.snd.fst
  refine T.len.vec fun F l j ↦ ?_
  have test := ownsCode (E := F) (J := fun i ↦ J i.1) (j := fun i ↦ i.2)
    (b := fun i ↦ b i.1) (arg.pull l) (w.pull l) j
  refine (test.ite ((T.pull l).get (i := fun i ↦ i.2) j)
    ((dummyCode arg).pull l)).congr fun i ↦ ?_
  unfold Task.partMenu
  split <;> rfl

theorem partDemandCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .integerVector ((J i).partDemand (b i))) := by
  have d := arg.snd.snd.snd.snd
  refine d.len.vector fun F l v ↦ ?_
  have test := siteCode (E := F) (J := fun i ↦ J i.1) (v := fun i ↦ i.2)
    (b := fun i ↦ b i.1) (arg.pull l) (w.pull l) v
  refine (test.ite ((d.pull l).get (i := fun i ↦ i.2) v) (Run.zeroQ F)).congr fun i ↦ ?_
  unfold Task.partDemand
  split <;> simp

theorem partCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) (u : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ ((J i).part (b i) (t i)).input) := by
  have target := arg.snd.fst.fst.both (arg.snd.fst.snd.fst.both u)
  refine (arg.fst.both (target.both ((partPathsCode arg w).both
    ((partMenusCode arg w).both (partDemandCode arg w))))).congr fun i ↦ ?_
  simp [Task.input,Labelling.input,Task.part,Value.groupIndex]
  exact ⟨rfl,congrArg Fin.val ((J i).L.e.symm_apply_apply (t i)).symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
