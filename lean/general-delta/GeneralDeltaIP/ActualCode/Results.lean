import GeneralDeltaIP.ActualCode.Basic
import GeneralDeltaIP.ActualChosen.Results
import GeneralDeltaIP.ActualKeep.Results
import GeneralDeltaIP.ActualScan.Results

/-! # One deterministic program that tests all relations and selects a basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

theorem repairCode : RepairCode := by
  let E := make Job.size Job.input inputWords
  have arg : Act E (fun i : Job ↦ request i.A i.B) := Act.arg _ rfl
  have proc : Computes E (fun i : Job ↦ reply i.A i.B) := by
    refine Core.chooseAct arg.fst arg.snd fun F inp ↦ ?_
    have mk := keepCode (A := Job.A) (B := Job.B) inp.fst.fst inp.fst.snd inp.snd
    obtain ⟨p,s,hs,code⟩ := selectCode (A := Job.A) inp.fst.fst inp.fst.snd mk Job.simple
    exact ⟨_,code,fun i ↦ ⟨p i,_,chosenKeeps i.A _ (s i) i.simple (hs i),rfl⟩⟩
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Job.size) (src := Job.input) (h := inputWords)
    (accept := fun i ↦ reply i.A i.B) data ok
  exact ⟨q,d,e,fun {_ _ _} A B h ↦ run ⟨_,_,_,A,B,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Actual
