import GeneralDeltaChallenges.DisplayReport
import GeneralDeltaIP.DisplayUnit.Results
import GeneralDeltaIP.DisplayBinary.Results
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.DisplayBranch.Results
import GeneralDeltaIP.RegularEnforce.Coverage
import GeneralDeltaIP.CoreFind.Active

/-! # Testing and tabulating exact sides of the display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Cap BinaryCode RecoverRegular
open scoped Classical

open private inclusionCode from GeneralDeltaIP.RegularEnforce.Coverage

theorem exactSideCode : ExactSideCode := by
  intro D Ω src n r H A h a cap
  have arg := bitData_iff.mp h
  have unit := bitData_iff.mp (unitCode (H := H) h)
  apply bitData_iff.mpr
  refine Binary.map arg.fst ((arg.snd.pair (bitData_iff.mp a)).pair unit) fun _ data ↦ ?_
  obtain ⟨B,code,span⟩ := saturatedCode D (H := H) data.fst.fst
    (fun i ↦ rho_le_iff.mp (cap i))
  have b := tableCode data.fst.fst.fst code
  have one := inclusionCode data.fst.snd b
  have two := inclusionCode b data.fst.snd
  refine (data.snd.conj (one.conj two)).iff fun i ↦ ?_
  rw [(sweep _).2,span,← le_antisymm_iff]
  rfl

private theorem flagCode (D : ℕ) (p : Bool) {Ω : Type} {src : Ω → Value}
    {n r a : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {X : ∀ i, Finset (Fin (n i))} {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (cap : ∀ i, rho (Cap.rowSpace (H i)) ≤ D) :
    Binary src (fun i ↦ .bit (decide (exactSide (slice (Cap.rowSpace (H i)) (↑(X i)) p)
      (slice (space (A i)) (↑(X i)) p)))) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (X i).card) ℤ) (B : Mat (X i).card),
        y = .pair (OddPivot.input M) (matrix B) ∧
        Cap.rowSpace M = segment (Cap.rowSpace (H i)) (X i) p ∧
        space B = segment (space (A i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst ((arg.snd.pair bin).pair mask) fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rationalSegment p (H := H) data.fst.fst data.snd
    obtain ⟨B,b,eb⟩ := binarySegment p (A := A) data.fst.snd data.snd
    exact ⟨_,m.both b.snd.snd,fun i ↦ ⟨_,M i,B i,rfl,em i,eb i⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d M B eq em eb using ok
  have data : Binary src (fun i ↦ .pair (OddPivot.input (M i)) (matrix (B i))) :=
    actCongr code eq
  have limit (i) : rho (Cap.rowSpace (M i)) ≤ D := by
    rw [em]
    exact (segmentCap _ _ p).trans (cap i)
  have check := exactSideCode D (H := M) (A := B)
    (bitData_iff.mpr (arg.fst.pair data.fst)) (bitData_iff.mpr data.snd) limit
  refine (bitData_iff.mp check).congr fun i ↦ congrArg Value.bit
    (decide_eq_decide.mpr ?_)
  rw [em,eb]
  exact (segmentScore _ _ _ _).2

theorem flagsCode : FlagsCode := by
  intro D Ω src n r a H X A h b m cap
  have test := fun p ↦ flagCode D p (H := H) (A := A) (X := X)
    (bitData_iff.mp h) (bitData_iff.mp b) (bitData_iff.mp m) cap
  exact bitData_iff.mpr ((test false).pair (test true))

theorem reportCode : ReportCode := by
  intro D Ω src n r a b k H A S home h bdata tree own cap
  have arg := bitData_iff.mp h
  have enc := bitData_iff.mp tree
  have len : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst enc fun _ t ↦ t.fst.snd.len
  apply bitData_iff.mpr
  unfold report
  refine Binary.tab len ?_
  let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have rdata := d.fst.seq (arg.pull Sigma.fst)
  have adata := d.fst.seq ((bitData_iff.mp bdata).pull Sigma.fst)
  have sdata := d.fst.seq (enc.pull Sigma.fst)
  let X := fun i : Steps k ↦ branch (S i.1) (home i.1) i.2
  have mask : Binary _ (fun i ↦ .mask (X i)) :=
    Binary.map rdata.fst ((rdata.snd.fst.pair sdata).pair d.snd) fun _ v ↦
      branchCode (Ω := Steps k) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2)
        (fun i ↦ own i.1) v.fst.fst v.fst.snd v.snd
  have other : Binary (fun i : Steps k ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .mask (X i)ᶜ) := by
    refine Binary.map rdata.fst mask fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  have check := fun (Y : ∀ i : Steps k, Finset (Fin (n i.1))) ↦ flagsCode D (Ω := Steps k)
    (H := fun i ↦ H i.1) (A := fun i ↦ A i.1) (X := Y)
    (bitData_iff.mpr rdata) (bitData_iff.mpr adata)
  exact (bitData_iff.mp (check X (bitData_iff.mpr mask) (fun i ↦ cap i.1))).pair
    (bitData_iff.mp (check (fun i ↦ (X i)ᶜ) (bitData_iff.mpr other) (fun i ↦ cap i.1)))

end GroupOptimization.GeneralDeltaIP.DisplayTree
