import GeneralDeltaIP.Paper6.ArityResults
import GeneralDeltaChallenges.Paper6ArityBatch

/-! # One binary algorithm for the full family of TU blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

theorem batchCode : BatchCode := by
  intro Ω src k h m n B code ready
  have data := bitData_iff.mp code
  let key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have arg := key.fst.seq (data.pull Sigma.fst)
  have block := Binary.map arg.fst (arg.snd.pair key.snd)
    (z := fun i ↦ (B i.1 i.2).data) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨J,out,ok⟩ := rawCode (R := fun i : Steps k ↦ B i.1 i.2)
    (bitData_iff.mpr block) (fun i ↦ ready i.1 i.2)
  obtain ⟨v,R,words,sound⟩ := networkCode (B := J) out fun i ↦ (ok i).1
  refine ⟨fun i j ↦ v ⟨i,j⟩,fun i j ↦ R ⟨i,j⟩,
    bitData_iff.mpr (Binary.tab data.snd.len (bitData_iff.mp words)),?_⟩
  intro i j
  have u := sound ⟨i,j⟩
  exact ⟨u.injective,u.partition,u.charts,
    fun q w ↦ ((ok ⟨i,j⟩).2 q w).symm.trans (u.exactRows q w),u.unique⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
