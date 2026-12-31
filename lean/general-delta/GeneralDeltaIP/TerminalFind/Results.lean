import GeneralDeltaIP.TerminalReport.Results
import GeneralDeltaIP.ShoreRoute.Results

/-! # Computing the terminal description on every signed factor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem attach (t h : ℕ) : Process (target t h) (found t h) := by
  intro Ω src z n L units dim data ok
  choose R rep dist using ok
  have run := liftProcess (report (qBound t)) h (L := R) units dim data rep
  exact bitRun_iff.mpr ((bitRun_iff.mp run).mono fun i _ hR ↦
    ⟨R i,hR,dist i,spectrum _ _ _ _ _ (rep i)⟩)

theorem find : Find := by
  intro D a
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (Gain.closeDisplay a) D
  let src := fun i : Ω ↦ i.input
  let t := level D a
  have arg : Binary src src := Act.arg _ rfl
  have first : Procedure src (fun i ↦ target t t i.n (Cap.rowSpace i.H)) := by
    obtain ⟨q,d,e,run⟩ := signedProgram D a
    exact ⟨q,d,e,fun i ↦ run i.H i.z i.full i.cap i.valid⟩
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp first
  exact bitRun_iff.mp (attach t t (src := src) (n := fun i ↦ i.n)
    (L := fun i ↦ Cap.rowSpace i.H) (z := y)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr code) ok)

theorem route : Route := by
  intro price
  apply afterComparison
  intro D hd a
  have base := Gain.convertPricing _ _ D D (find D a) (price D hd a)
  exact (Gain.centerPrice D D a base).narrow

end GroupOptimization.GeneralDeltaIP.Terminals
