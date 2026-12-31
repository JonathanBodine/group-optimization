import GeneralDeltaIP.ShoreLift.Results
import GeneralDeltaIP.ShoreStructure.Results
import GeneralDeltaIP.DisplayProduct.Results

/-! # Direct computation of signed approximations to all centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem process (t h : ℕ) : Process (prepared t h) (comparisons t h) := by
  intro Ω src z n L units dim data ok
  choose R rep dist using ok
  obtain ⟨y,code,correct⟩ := Procedure.iff_binary.mp
    (bitRun_iff.mp (liftProcess (structureCode t) h (L := R) units dim data rep))
  exact bitRun_iff.mpr (code.result fun i ↦ ⟨R i,correct i,dist i⟩)

theorem convert : Convert := by
  intro D t h
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (prepared t h) D
  let src := fun i : Ω ↦ i.input
  have arg : Binary src src := Act.arg _ rfl
  exact bitRun_iff.mp (process t h (src := src) (n := fun i ↦ i.n)
    (L := fun i ↦ Cap.rowSpace i.H) (z := fun i ↦ i.z)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr arg.snd.snd.snd) (fun i ↦ i.valid))

theorem fromOriginal : FromOriginal := by
  intro D a
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (Gain.closeDisplay a) D
  let src := fun i : Ω ↦ i.input
  let t := level D a
  have arg : Binary src src := Act.arg _ rfl
  have first : Procedure src (fun i ↦ prepared t t i.n (Cap.rowSpace i.H)) := by
    obtain ⟨q,d,e,run⟩ := prepare D a
    exact ⟨q,d,e,fun i ↦ run i.H i.z i.full i.cap i.valid⟩
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp first
  exact bitRun_iff.mp (process t t (src := src) (n := fun i ↦ i.n)
    (L := fun i ↦ Cap.rowSpace i.H) (z := y)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr code) ok)

end GroupOptimization.GeneralDeltaIP.Shore
