import GeneralDeltaIP.AstraApprox.Parity
import GeneralDeltaIP.ShoreProgram.Results

/-! # Theorem B. Computing the private matrices and the signed incidence output. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open private productAct from GeneralDeltaIP.PortPanelCode.Results


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

variable {Ω : Type} {src : Ω → Value} {n r a m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) ℤ}

variable {S : ∀ i, Shore.Family (n i)}

set_option maxHeartbeats 800000 in
theorem makeFrame (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i))) (enc : Binary src (fun i ↦ masks (S i)))
    (pre : ∀ i, Partition (S i) ∧ Fitted (Cap.rowSpace (H i)) (S i) ∧
      Plot (Cap.rowSpace (H i)) (Binary.rowSpace (A i)) (S i) (g i)) :
    Procedure src (fun i ↦ goodFrame (Cap.rowSpace (H i)) (g i)) := by
  let input := bitData_iff.mpr arg
  let sets := bitData_iff.mpr enc
  obtain ⟨p,D,tables,good⟩ := Shore.compile (S := S) (H := H) input sets fun i ↦ (pre i).2.1
  let e := fun i ↦ cells (pre i).1
  have phys (i) : ⇑(e i).symm = physical (S i) := rfl
  have tab := bitData_iff.mp tables
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ (f : ℕ) (F : PortMap.Panel (n i) (n i * 3) f),
        y = F.encode ∧ panelMatches (D i) (ports (n i)) (e i) F) := by
    refine Gain.Reading.Core.chooseAct arg.fst (enc.pair tab) fun _ a ↦ ?_
    obtain ⟨f,F,code,spec⟩ := assemblePanel (S := S) (D := D) (e := e)
      a.fst a.snd phys (fun i ↦ (good i).1)
    exact ⟨_,code,fun i ↦ ⟨f i,F i,rfl,(spec i).2⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose f F eq matchesF using spec
  have panel : Binary src (fun i ↦ (F i).encode) := actCongr code eq
  have rat := productAct arg.fst panel.fst arg.snd.snd panel.snd.snd.fst
  have bin := productAct arg.fst panel.fst mat panel.snd.snd.fst
  have prod : Binary src (fun i ↦ RecoverRegular.capSource (H i * (F i).X)) :=
    arg.fst.pair (panel.fst.pair rat)
  obtain ⟨_,out,sol⟩ := graphLift (g := g) (H := fun i ↦ H i * (F i).X)
    (A := fun i ↦ A i * (F i).X) prod bin (fun i ↦
      reducedPlot _ _ (good i).2 (phys i) (matchesF i) (pre i).2.2)
  choose t q Y bound ok shape using sol
  have gram : Binary src (fun i ↦ .integerMatrix (Y i)ᵀ) := actCongr out shape
  have back := productAct arg.fst arg.snd.fst gram panel.snd.snd.snd
  have names : Binary src (fun i ↦ Terminals.lists (Y i)) :=
    Binary.map arg.fst (arg.snd.fst.pair gram) fun _ v ↦
      Terminals.listsCode (A := Y) v.fst v.snd
  have res : Binary src (fun i ↦ (frame (S i) (F i) (Y i)).encode) :=
    enc.pair (names.pair (panel.snd.fst.pair back))
  exact res.result fun i ↦ ⟨_,_,rfl,bound i,rebuildFrame (H i) (Y i) (pre i).1
    (good i).2 (phys i) (matchesF i) (ok i)⟩

theorem refineFrame (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i))) (ms : Binary src (fun i ↦ masks (S i)))
    (pre : ∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
      Plot (Cap.rowSpace (H i)) (Binary.rowSpace (A i)) (S i) (g i)) :
    Procedure src (fun i ↦ goodFrame (Cap.rowSpace (H i)) (g i)) := by
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ T, y = masks T ∧ Refinement (Cap.rowSpace (H i)) (S i) T) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair ms) fun _ a ↦ ?_
    obtain ⟨T,out,ok⟩ := refineCode (H := H) (S := S) a.fst a.snd
      (fun i ↦ ⟨(pre i).1,(pre i).2.1⟩)
    exact ⟨_,out,fun i ↦ ⟨T i,rfl,ok i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose T eq fine using spec
  have enc : Binary src (fun i ↦ masks (T i)) := actCongr code eq
  exact makeFrame (g := g) (H := H) (A := A) (S := T) arg mat enc
    (fun i ↦ refinePlot (pre i).1 (pre i).2.1 (fine i) (pre i).2.2)

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
