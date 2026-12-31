import GeneralDeltaChallenges.ShoreAttempt
import GeneralDeltaIP.ShoreCompile.Results
import GeneralDeltaIP.ShoreColumns.Results
import GeneralDeltaIP.PortPanelCode.Results

namespace GroupOptimization.GeneralDeltaIP.Shore

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program PortMap
open scoped Classical

theorem attemptOf (assembled : Assemble) (hs : Sound) : Attempt := by
  intro h k Ω src n r S H input sets pre
  obtain ⟨p,D,tables,good⟩ := compile (S := S) (H := H) input sets fun i ↦ (pre i).2.1
  let e := fun i ↦ cells (pre i).1
  have phys (i) : ⇑(e i).symm = physical (S i) := rfl
  have arg := bitData_iff.mp input
  have enc := bitData_iff.mp sets
  have tab := bitData_iff.mp tables
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ (f : ℕ) (F : PortMap.Panel (n i) (n i * 3) f),
        y = F.encode ∧ panelMatches (D i) (ports (n i)) (e i) F) := by
    refine Gain.Reading.Core.chooseAct arg.fst (enc.pair tab) fun _ a ↦ ?_
    obtain ⟨f,F,code,spec⟩ := assembled (S := S) (D := D) (e := e)
      a.fst a.snd phys (fun i ↦ (good i).1)
    exact ⟨_,code,fun i ↦ ⟨f i,F i,rfl,(spec i).2⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose f F eq matchesF using spec
  have panel : Binary src (fun i ↦ (F i).encode) := actCongr code eq
  have sound := fun i ↦ hs (h := h) (k := k) (S i) (D i) (e i) (F i) (H i)
    (pre i).1 (good i).2 (phys i) (matchesF i) (pre i).2.2
  have dim := (((indexBound arg.snd.fst).add (indexBound panel.fst)).add
    (indexBound (Act.len panel.snd.fst))).add (indexBound (Act.len arg.snd.snd))
  obtain ⟨_,_,_,run⟩ := panelCode h (2*k)
  obtain ⟨y,raw,ok⟩ := subroutine (arg.pair panel) dim fun i ↦ run (F i) (H i) (sound i).1
  have shape (i) : ∃ (b : Bool) (v : Value), y i = .pair (.bit b) v := by
    rcases ok i with ⟨_,no⟩|⟨_,_,_,yes⟩
    · exact ⟨false,_,no⟩
    exact ⟨true,_,yes⟩
  choose b v read using shape
  have out := (show Binary src y from raw).congr read
  have valid := fun i ↦ (sound i).2 (y i) (ok i)
  apply bitRun_iff.mpr
  refine Procedure.branch (C := fun i ↦ b i = true) (out.fst.congr fun _ ↦ by simp) ?_ ?_
  · have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    refine ((yes.pair (enc.pair (tab.pair (panel.pair out.snd)))).pull Subtype.val).result
      fun i ↦ ?_
    have h := valid i.val
    rw [read,i.property] at h
    exact h
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine ((no.pair no).pull Subtype.val).result fun i ↦ ?_
  have h := valid i.val
  rw [read,Bool.eq_false_iff.mpr i.property] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Shore
