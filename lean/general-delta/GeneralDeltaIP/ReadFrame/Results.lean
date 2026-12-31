import GeneralDeltaChallenges.ReadFrame
import GeneralDeltaIP.ShoreBoth.Results
import GeneralDeltaIP.Complement.Results

/-! # Recovering the row generators selected by the orientation bit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open private dualInput from GeneralDeltaIP.DisplayRational.Results

theorem readFrame : ReadFrame := by
  intro q Ω src n L z units dim data ok
  choose p F aux valid eq supplied enc using ok
  have arg := (bitData_iff.mp data).congr enc
  let H (i) := Gain.stack (F i).M (F i).P
  have mat : Binary src (fun i ↦ .integerMatrix (H i)) :=
    Gain.stackCode (H := fun i ↦ (F i).M) (K := fun i ↦ (F i).P)
      (bitData_iff.mp units) arg.snd.fst.snd.snd.fst arg.snd.fst.snd.snd.snd
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ K : Matrix (Fin (n i)) (Fin (n i)) ℤ, y = OddPivot.input K ∧
        Cap.rowSpace K = dual (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct (bitData_iff.mp units)
      ((bitData_iff.mp dim).pair mat) fun _ a ↦ ?_
    obtain ⟨K,out,spec⟩ := dualInput (H := H) a
    exact ⟨_,out,fun i ↦ ⟨K i,rfl,spec i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose K repr space using spec
  have dualCode : Binary src (fun i ↦ OddPivot.input (K i)) := actCongr code repr
  let y (i) := if p i then Value.integerMatrix (K i) else Value.integerMatrix (H i)
  have out : Binary src y := Binary.map (bitData_iff.mp units)
    (arg.fst.pair (dualCode.snd.pair mat)) fun _ a ↦ a.fst.ite a.snd.fst a.snd.snd
  have recover (i) : ∃ r : ℕ, ∃ A : Matrix (Fin r) (Fin (n i)) ℤ,
      y i = .integerMatrix A ∧ Cap.rowSpace A = L i := by
    have base : Cap.rowSpace (H i) = polar (p i) (L i) :=
      (Gain.Complement.stack_space _ _).trans (eq i).symm
    cases side : p i
    · exact ⟨_,H i,by simp [y,side],by simpa [side,polar] using base⟩
    exact ⟨_,K i,by simp [y,side],by rw [space,base,side]; simp [polar]⟩
  choose r A rep span using recover
  exact ⟨r,A,bitData_iff.mpr (out.congr rep),span⟩

end GroupOptimization.GeneralDeltaIP.Terminals
