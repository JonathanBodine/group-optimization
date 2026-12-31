import GeneralDeltaIP.ShoreSound.Results
import GeneralDeltaIP.ShoreAttempt.Results
import GeneralDeltaIP.ShoreAssemble.Results

/-! # The signed approximation program for a specified partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem toPorts : ToPorts := toPortsOf position

theorem attempt : Attempt := attemptOf assemblePanel sound

theorem approximation : Approximate := by
  intro n h k S L part fit cap cov
  obtain ⟨H,_,eq⟩ := Cap.exists_presentation L
  generalize finrank ℚ L = r at H
  subst L
  let src := fun _ : Unit ↦ Value.pair (RecoverRegular.capSource H) (masks S)
  have arg := TrimodularIP.Margin.Binary.arg (fun _ : Unit ↦ RecoverRegular.capSource H)
    (fun _ ↦ masks S)
  obtain ⟨_,_,_,run⟩ := attempt h k (Ω := Unit) (src := src) (S := fun _ ↦ S)
    (H := fun _ ↦ H) (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd)
    (fun _ ↦ ⟨part,fit,cap⟩)
  obtain ⟨_,y,_,_,_,_,ok⟩ := run ()
  rcases ok with fail|⟨X,z,dist,supp,_⟩
  · exact (fail.1 cov).elim
  exact ⟨X,z,dist,supp⟩

end GroupOptimization.GeneralDeltaIP.Shore
