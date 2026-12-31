import GeneralDeltaChallenges.DisplayProduct
import GeneralDeltaIP.DisplayTree.Results
import GeneralDeltaIP.DisplayOrder.Results
import GeneralDeltaIP.DisplayReport.Results
import GeneralDeltaIP.DisplayPivot.Results
import GeneralDeltaIP.SignFinish.Results
import GeneralDeltaIP.BagPacking.Local
import GeneralDeltaIP.BitPrograms.Results

/-! # Finding a clean center or a strictly decreasing split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open RecoverRegular BinaryCode
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n r m b k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem buildCode (data : Binary src (fun i ↦ capSource (M i)))
    (pos : ∀ i, 0 < n i) (tu : ∀ i, (M i).IsTotallyUnimodular) :
    ∃ (b k : Ω → ℕ) (S : ∀ i, SignedTree (n i) (b i) (k i)),
      Binary src (fun i ↦ (S i).encode) ∧ ∀ i, Model (M i) (S i) := by
  obtain ⟨q,d,e,C,run⟩ := build
  have dim := (indexBound (Act.len data.snd.snd)).add (indexBound data.snd.fst)
  obtain ⟨_,code,ok⟩ := subroutine data dim fun i ↦ run _ _ (M i) (pos i) (tu i)
  choose b k S _ _ model eq using ok
  exact ⟨b,k,S,actCongr code eq,model⟩

/-- A split is already in the required format. A center needs the two
presentations and the signed tree attached to its index. -/
private theorem packPivot {t : ℕ} {W : ∀ i, Space (n i)} {y : Ω → Value}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (M i)))
    (tree : Binary src (fun i ↦ (S i).encode))
    (pos : ∀ i, 0 < n i) (tu : ∀ i, (M i).IsTotallyUnimodular)
    (model : ∀ i, Model (M i) (S i)) (own : ∀ i, Packing.Owns (S i) (home i))
    (span : ∀ i, Binary.rowSpace (M i) = W i)
    (bound : ∀ i, score (Cap.rowSpace (H i)) (W i) ≤ t)
    (out : Binary src y)
    (ok : ∀ i, pivot (Cap.rowSpace (H i)) (W i) (S i) (home i) (y i)) :
    Procedure src (fun i ↦ one t (Cap.rowSpace (H i)) (W i)) := by
  let accept := fun i ↦ one t (Cap.rowSpace (H i)) (W i)
  have shape (i) : ∃ flag z, y i = .pair (.bit flag) z ∧
      (flag = true → accept i (y i)) ∧
      (flag = false → accept i (.pair (.bit flag) (.pair (capSource (H i))
        (.pair (.integerMatrix (M i)) (.pair (S i).encode z))))) := by
    rcases ok i with ⟨u,ready,eq⟩ | split
    · refine ⟨false,_,eq,by simp,fun _ ↦ .inl ⟨record (H i) (M i) (S i) u,?_,rfl⟩⟩
      exact ⟨_,_,_,_,H i,M i,S i,home i,u,pos i,rfl,tu i,model i,own i,
        by rw [span]; exact bound i,by rw [span]; exact ready,rfl⟩
    obtain ⟨X,p,q,h,eq⟩ := split
    exact ⟨true,_,eq,fun _ ↦ .inr ⟨X,p,q,h,eq⟩,by simp⟩
  choose flag z eq yes no using shape
  have data := out.congr eq
  refine Procedure.branch (C := fun i ↦ flag i = true) (data.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (out.pull Subtype.val).result fun i ↦ yes i.val i.property
  have center := data.fst.pair (arg.pair (mat.pair (tree.pair data.snd)))
  exact (center.pull Subtype.val).result fun i ↦ no i.val (Bool.eq_false_iff.mpr i.property)

theorem single : Single := by
  intro t Ω src n r a H A h bin reg pos bound
  have arg := bitData_iff.mp h
  let M := fun i ↦ SignTable.witness (A i)
  have mat : Binary src (fun i ↦ .integerMatrix (M i)) :=
    (SignTable.answerCode (A := A) (bitData_iff.mp bin)).snd
  have valid := fun i ↦ (SignTable.witness_ok (A i)).mp (reg i)
  have tu := fun i ↦ (valid i).1
  have span := fun i ↦ (valid i).2.2
  obtain ⟨b,k,S,tree,model⟩ := buildCode (M := M)
    (arg.fst.pair (arg.snd.fst.pair mat)) pos tu
  choose home own using fun i ↦ Packing.exists_home (model i).1
  have cap (i) : Cap.rho (Cap.rowSpace (H i)) ≤ t := by
    have hi := bound i
    unfold score at hi
    omega
  have flags := reportCode t (H := H) (A := A) (S := S) (home := home)
    h bin (bitData_iff.mpr tree) own cap
  have run : Computes (binaryEnv src) (fun i ↦
      pivot (Cap.rowSpace (H i)) (space (A i)) (S i) (home i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst
      ((arg.snd.fst.pair tree).pair (bitData_iff.mp flags)) fun _ data ↦ ?_
    refine pivotCode (L := fun i ↦ Cap.rowSpace (H i)) (W := fun i ↦ space (A i))
      (S := S) (home := home) data.fst.fst data.fst.snd data.snd own fun i j ↦ ?_
    rw [← span]
    exact width (model i) (own i) j
  obtain ⟨y,out,ok⟩ := run
  exact bitRun_iff.mpr (packPivot (H := H) (M := M) (S := S) (home := home)
    (W := fun i ↦ space (A i)) arg mat tree pos tu model own span bound out ok)

end GroupOptimization.GeneralDeltaIP.DisplayTree
