import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaChallenges.RegularTake
import GeneralDeltaIP.RegularPorts.Results
import GeneralDeltaIP.RegularEncoding.Results
import GeneralDeltaIP.RegularMin.Results
import GeneralDeltaIP.RegularCost.Results
import GeneralDeltaIP.RegularExpand.Results
import GeneralDeltaIP.RegularForward.Results
import GeneralDeltaIP.RegularPush.Results
import GeneralDeltaIP.RegularRelation.Results
import GeneralDeltaIP.SignFinish.Results

/-! # Replacing a least cut by its port presentation -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {n p b : ℕ} {A : Mat n} {S : Finset (Fin n)} {F : Box n p}

private theorem cost_transfer (stop : stuck (space A) b) (cut : least (space A) S)
    (bad : ¬ Regular (upper (space A) Sᶜ)) (ports : Ports (space A) S F)
    (cost : regularCost (space A) ≤ b+1) :
    Regular (space (extended A S F)) ∧ regularCost (space (forward A S F)) ≤ b+1 := by
  obtain ⟨W,reg,bound⟩ := (regularCost_le_iff _ _).mp cost
  have data := (minTransfer stop reg bound).1 S
  have agree := (data.2.1 cut.1).2.resolve_right fun other ↦ bad (by
    rw [other.1]
    exact ((shores W Sᶜ).2.2.2.2.2 reg).1)
  obtain ⟨ok,reg',le⟩ := forwardRegular reg agree (data.2.2.mp cut) ports
  rw [extended_ok,forward_ok]
  exact ⟨ok,(regularCost_le _ reg').trans (le.trans bound)⟩

private theorem back_graph (A : Mat n) (S : Finset (Fin n)) (F : Box n p)
    (D : Mat (Sᶜ.card + p)) :
    space (back (n := n) (graphLink A S F) D) = expand (space A) S F (space D) := by
  ext x
  rw [mem_back]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨hx,rfl⟩ := (graphLink_ok A S F x y).mp h
    exact ⟨hx,hy⟩
  exact fun h ↦ ⟨_,h.2,(graphLink_ok A S F x _).mpr ⟨h.1,rfl⟩⟩

private theorem lift_cut (stop : stuck (space A) b) (cut : least (space A) S)
    (bad : ¬ Regular (upper (space A) Sᶜ)) (ports : Ports (space A) S F)
    (reg : Regular (space (extended A S F))) :
    lifts (space A) (b+1) (forward A S F) (graphLink A S F) := by
  refine ⟨fun cost ↦ (cost_transfer stop cut bad ports cost).2,fun h D answer ↦ ?_⟩
  rw [saved,close,forward_ok] at answer
  rw [saved,close,back_graph]
  obtain ⟨⟨regular,le⟩,cover⟩ := answer
  exact ⟨⟨expandRegular cut.1.1 ports ((extended_ok A S F).mp reg) regular cover,
    (expandCost (space D) ports).trans le⟩,pushCover cut.1.1 ports cover⟩

theorem takeCut : TakeCut := by
  intro b h Ω src n A S input dataS stop cut bad
  have arg := bitData_iff.mp input
  have mask := bitData_iff.mp dataS
  have computed : Computes (binaryEnv src) fun i y ↦
      ∃ (p : ℕ) (F : Box (n i) p), Ports (space (A i)) (S i) F ∧
        y = .pair (SignTable.source (extended (A i) (S i) F))
          (.pair (SignTable.source (forward (A i) (S i) F)) (matrix (graphLink (A i) (S i) F))) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.pair mask) fun _ input ↦ ?_
    obtain ⟨p,F,ok,size,mat⟩ := portCode (A := A) (S := S) input.fst input.snd
      (fun i ↦ (cut i).1.1)
    have ext := extendedCode (A := A) (S := S) input.fst input.snd size mat
    have next := forwardCode (A := A) (S := S) input.fst input.snd size mat
    have link := graphLinkCode (A := A) (S := S) input.fst input.snd size mat
    have seed := input.fst.fst
    exact ⟨_,(seed.both (ext.len.both ext)).both ((seed.both (next.len.both next)).both link),
      fun i ↦ ⟨_,_,ok i,rfl⟩⟩
  obtain ⟨v,code,ok⟩ := computed
  choose p F ports eq using ok
  have data := (show Binary src v from code).congr eq
  have check := SignTable.answerCode (A := fun i ↦ extended (A i) (S i) (F i)) data.fst
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine Procedure.branch (C := fun i ↦ Regular (space (extended (A i) (S i) (F i))))
    check.fst ?_ ?_
  · exact ((no.pair data.snd).pull Subtype.val).result fun i ↦
      .inr ⟨_,shorter (cut i.val).1 (ports i.val),_,_,
        lift_cut (stop i.val) (cut i.val) (bad i.val) (ports i.val) i.property,rfl⟩
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  exact ((yes.pair (no.pair no)).pull Subtype.val).result fun i ↦
    .inl ⟨_,.inl ⟨fun cost ↦ i.property
      (cost_transfer (stop i.val) (cut i.val) (bad i.val) (ports i.val) cost).1,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
