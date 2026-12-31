import GeneralDeltaChallenges.DisplayProduct
import GeneralDeltaIP.DisplayBinary.Results
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.DisplayJoin.Results
import GeneralDeltaIP.CoreFind.Active
import GeneralDeltaIP.BitPrograms.Results

/-! # Recursing on a pair of shores and combining the returned products -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open BinaryCode
open scoped Classical

private theorem child {t h : ℕ} (plan : Plan t h) (p : Bool)
    {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (reg : ∀ i, Binary.Regular (space (A i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (budget : ∀ i, score (Cap.rowSpace (H i)) (space (A i)) ≤ h+1)
    (drop : ∀ i, smaller (Cap.rowSpace (H i)) (space (A i)) (↑(X i)) p) :
    Procedure src (fun i ↦ prepared t h _ (segment (Cap.rowSpace (H i)) (X i) p)) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (X i).card) ℤ) (B : RecoverRegular.Mat (X i).card),
        y = .pair (OddPivot.input M) (SignTable.source B) ∧
        Cap.rowSpace M = segment (Cap.rowSpace (H i)) (X i) p ∧
        space B = segment (space (A i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst ((arg.snd.pair bin).pair mask) fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rationalSegment p (H := H) data.fst.fst data.snd
    obtain ⟨B,b,eb⟩ := binarySegment p (A := A) data.fst.snd data.snd
    exact ⟨_,m.both b,fun i ↦ ⟨_,M i,B i,rfl,em i,eb i⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d M B eq em eb using ok
  have data : Binary src (fun i ↦ .pair (OddPivot.input (M i)) (SignTable.source (B i))) :=
    actCongr code eq
  have valid (i) : Binary.Regular (space (B i)) := by
    rw [eb]
    exact segmentRegular _ _ (reg i)
  have low (i) : score (Cap.rowSpace (M i)) (space (B i)) ≤ h := by
    rw [em,eb,(segmentScore _ _ _ _).1]
    have dec := drop i
    unfold smaller at dec
    convert Nat.lt_succ_iff.mp (lt_of_lt_of_le dec (budget i)) using 2
  have run := bitRun_iff.mp (plan (H := M) (A := B)
    (bitData_iff.mpr (arg.fst.pair data.fst)) (bitData_iff.mpr data.snd) valid low)
  exact run.mono fun i _ hi ↦ by rw [← em]; exact hi

theorem children : Children := by
  intro t h ht plan p q Ω src n r a H A X data cmp reg sel budget parts
  have arg := bitData_iff.mp data
  have bin := bitData_iff.mp cmp
  have mask := bitData_iff.mp sel
  have other : Binary src (fun i ↦ .mask (X i)ᶜ) := by
    refine Binary.map arg.fst mask fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  obtain ⟨l,left,hl⟩ := Procedure.iff_binary.mp (child plan p (H := H) (A := A)
    arg bin reg mask budget fun i ↦ (parts i).2.1)
  obtain ⟨r',right,hr⟩ := Procedure.iff_binary.mp (child plan q (H := H) (A := A)
    (X := fun i ↦ (X i)ᶜ) arg bin reg other budget fun i ↦ by
      rw [Finset.coe_compl]
      exact (parts i).2.2)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  apply bitRun_iff.mpr
  refine (yes.pair (mask.pair (left.pair right))).result fun i ↦ ?_
  obtain ⟨V,v,hv⟩ := hl i
  obtain ⟨Y,y,hy⟩ := hr i
  refine ⟨assemble (X i) V Y, .inr ⟨X i,V,Y,l i,r' i,rfl,v,y,rfl⟩,?_⟩
  apply (joinCost _ _ p q V Y).trans
  rw [loss]
  have cut := (parts i).1
  have bound := (budget i).trans ht
  omega

end GroupOptimization.GeneralDeltaIP.DisplayTree
