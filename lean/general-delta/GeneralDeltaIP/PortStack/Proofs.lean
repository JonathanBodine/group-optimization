import GeneralDeltaChallenges.PortStack
import GeneralDeltaIP.PortLift.Results
import GeneralDeltaIP.ThreePowers.Results

/-! # Certifying the numerical output and the actual private and public matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

open private allowed_of_respects from GeneralDeltaIP.PortFinish.Results

theorem concludeOf (fw : Forward) (bw : Backward) (solid' : Solid) : Conclude := by
  intro I Y _ _ E _ p D n N f r h b valid σ e F H matched fit out ok
  rcases ok with fail|⟨t,A,ans,rfl⟩
  · exact .inl fail.2
  refine .inr ⟨_,A,rfl,ans,?_⟩
  let L := copies (Cap.rowSpace H) e.symm
  rw [fw σ e F matched H] at ans
  have undo : copies (code ℚ D σ L) σ.symm = coefficients ℚ D L :=
    copies_leftInverse _ σ.apply_symm_apply
  have covered : allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) :=
    allowed_of_respects σ (by rw [undo]; exact (roundTrip valid L fit).1) ans.exactAdd
  refine ⟨solid' valid σ e F A matched covered ans.simple ans.root,?_,?_⟩
  · rw [bw σ e F matched A,output,dyadic,spectrum_copies e.surjective,
      (preserve valid _ covered).1,spectrum_copies σ.symm.surjective]
    exact (powers A ans.simple ans.root).2
  rw [bw σ e F matched A]
  have near' := finish valid σ e L A fit ans
  rwa [show copies L e = Cap.rowSpace H from copies_leftInverse _ e.symm_apply_apply] at near'

theorem panelProgramOf (fw : Forward) (con : Conclude) (run : PanelCode) : PanelProgram := by
  intro h k
  obtain ⟨q,d,l,call⟩ := run h (2*k)
  refine ⟨q,d,l,?_⟩
  intro I Y _ _ E _ p D n N f r valid σ e F H matched fit cap W dist graph
  obtain ⟨small,_,nearby⟩ := start (h := h) valid σ _ W fit
    (by rw [rho_copies e.symm.surjective]; exact cap) dist graph
  rw [← fw σ e F matched H] at small nearby
  obtain ⟨time,y,exec,calls,fast,bits,cert⟩ := call F H small
  refine ⟨time,y,exec,calls,fast,bits,?_⟩
  rcases con valid σ e F H matched fit y cert with fail|done
  · rcases cert with fail'|⟨t,A,_,ok⟩
    · exact (fail'.1 nearby).elim
    simp [fail,withResult,noResult] at ok
  exact done

end GroupOptimization.GeneralDeltaIP.PortMap
