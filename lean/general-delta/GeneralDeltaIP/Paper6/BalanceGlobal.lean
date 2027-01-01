import GeneralDeltaIP.Paper6.BalanceBudget
import GeneralDeltaIP.FlowComplete.Results

/-! # The signed-balance solver with a global packing bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}

theorem binary_solve {p g} (ord : ∀ i, (J i).L.m ≤ g)
    (ok : ∀ i, Valid (J i).A (J i).T p) :
    BitRun (fun i ↦ (J i).input) (fun i ↦ (J i).reply) := by
  let src := fun i ↦ (J i).input
  have h : Binary src src := Binary.arg _ _
  obtain ⟨yes,x,output,correct⟩ := Flow.tablePricing p g (Ω := Ω) (src := src)
    (L := fun i ↦ (J i).L) (A := fun i ↦ (J i).A)
    (T := fun i ↦ (J i).T) (d := fun i ↦ (J i).d)
    (bitData_iff.mpr h.fst) (bitData_iff.mpr h.snd.fst) (bitData_iff.mpr h.snd.snd.fst)
    (bitData_iff.mpr h.snd.snd.snd.fst) (bitData_iff.mpr h.snd.snd.snd.snd) ord ok
  obtain ⟨q,a,b,run⟩ := output
  refine ⟨q,a,b,fun i ↦ ?_⟩
  obtain ⟨t,v,r,o,u,w,hv⟩ := run i
  exact ⟨t,v,r,o,u,w,yes i,x i,hv,correct i⟩

theorem global_execute {p g} (ord : ∀ i, (J i).L.m ≤ g)
    (ok : ∀ i, Valid (J i).A (J i).T p) (size : Time E.N (fun i ↦ (J i).size))
    (arg : Act E (fun i ↦ (J i).input)) : Computes E (fun i ↦ (J i).reply) := by
  have short := mapAct arg.fst arg (fun _ x ↦ shortCode (J := J) g x)
  have v := fun i ↦ (J i).short_valid g (ord i) (ok i)
  obtain ⟨q,a,b,run⟩ := binary_solve (J := fun i ↦ (J i).short g) ord v
  obtain ⟨y,out,hy⟩ := subroutine short (budget (J := J) (g := g) ok size) run
  exact ⟨y,out,fun i ↦ (J i).transfer g (ok i) (hy i)⟩

theorem uniform {B : Task → Prop}
    (solve : ∀ {Ω : Type} {J : Ω → Task} {E : Env Ω},
      (∀ i, B (J i)) → Time E.N (fun i ↦ (J i).size) →
      Act E (fun i ↦ (J i).input) → Computes E (fun i ↦ (J i).reply)) :
    ∃ (q : ICode) (u e : ℕ), ∀ J : Task, B J → Runs q u e J.size J.input J.reply := by
  by_contra bad
  let D := ICode × ℕ × ℕ
  have miss (p : D) : ∃ J : Task, B J ∧ ¬ Runs p.1 p.2.1 p.2.2 J.size J.input J.reply := by
    by_contra h
    exact bad ⟨p.1,p.2.1,p.2.2,fun J b ↦ not_not.mp fun no ↦ h ⟨J,b,no⟩⟩
  choose f ok fails using miss
  let src := fun i ↦ (f i).input
  let size := fun i ↦ (f i).size
  have words : Time size (fun i ↦ (src i).words) := Task.words (A := f) Small.base
  let E := make size src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨y,out,h⟩ := solve (E := E) (J := f) ok Small.base arg
  obtain ⟨p,a,b,run⟩ := Act.finish (N := size) (src := src) (h := words)
    (accept := fun i ↦ (f i).reply) out h
  exact fails (p,a,b) (run _)

theorem globalSolver : GlobalSolver := by
  intro p g
  obtain ⟨q,u,e,h⟩ := uniform (B := fun J ↦ J.L.m ≤ g ∧ Valid J.A J.T p)
    (fun {_ J _} ok ↦ global_execute (J := J) (fun i ↦ (ok i).1) (fun i ↦ (ok i).2))
  exact ⟨q,u,e,fun J ord ok ↦ h J ⟨ord,ok⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
