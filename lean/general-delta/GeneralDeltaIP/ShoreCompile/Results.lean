import GeneralDeltaChallenges.ShoreCompile
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.PortBlockProgram.Results
import GeneralDeltaIP.CoreFind.Active

namespace GroupOptimization.GeneralDeltaIP.Shore

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open DisplayTree RecoverRegular
open scoped Classical

private theorem segmentCode (p : Bool) {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    ∃ (d : Ω → ℕ) (B : ∀ i, Matrix (Fin (d i)) (Fin (X i).card) ℤ),
      Binary src (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) p := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (B : Matrix (Fin d) (Fin (X i).card) ℤ),
        y = OddPivot.input B ∧ Cap.rowSpace B = segment (Cap.rowSpace (H i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair mask) fun _ data ↦ ?_
    obtain ⟨d,B,out,eq⟩ := rationalSegment p (H := H) (X := X) data.fst data.snd
    exact ⟨_,out,fun i ↦ ⟨d i,B i,rfl,eq i⟩⟩
  obtain ⟨_,out,ok⟩ := run
  choose d B enc eq using ok
  exact ⟨d,B,actCongr out enc,eq⟩

theorem compile : Compile := by
  intro Ω src n r S H data code fit
  have arg := bitData_iff.mp data
  have enc := bitData_iff.mp code
  let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have mat := d.fst.seq (arg.pull Sigma.fst)
  have family := d.fst.seq (enc.pull Sigma.fst)
  let X := fun i : Steps n ↦ S i.1 i.2
  have mask : Binary _ (fun i ↦ .mask (X i)) :=
    Binary.map mat.fst (family.pair d.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨_,U,left,lu⟩ := segmentCode true (H := fun i : Steps n ↦ H i.1) (X := X) mat mask
  obtain ⟨_,V,right,rv⟩ := segmentCode false (H := fun i : Steps n ↦ H i.1) (X := X) mat mask
  obtain ⟨p,B,out,ok⟩ := PortChart.blockProgram (U := U) (V := V)
    (bitData_iff.mpr mat.fst) (bitData_iff.mpr left.fst)
    (bitData_iff.mpr left.snd) (bitData_iff.mpr right.snd) (fun i ↦ by
      rw [lu,rv]
      exact fit i.1 i.2)
  refine ⟨fun i j ↦ p ⟨i,j⟩,fun i j ↦ B ⟨i,j⟩,bitData_iff.mpr ?_,fun i ↦
    ⟨fun j ↦ (ok ⟨i,j⟩).1,fun j ↦ ?_⟩⟩
  · exact Binary.tab arg.snd.fst (bitData_iff.mp out)
  have read := (ok ⟨i,j⟩).2
  rw [lu,rv] at read
  exact read

end GroupOptimization.GeneralDeltaIP.Shore
