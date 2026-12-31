import GeneralDeltaChallenges.ShoreBoth
import GeneralDeltaIP.ShoreRefine.Results
import GeneralDeltaIP.ShoreProgram.Results
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.Cap.Duality

namespace GroupOptimization.GeneralDeltaIP.Shore

open Binary DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open private dualInput from GeneralDeltaIP.DisplayRational.Results
open scoped Classical

theorem coarse : Coarse := by
  intro h k Ω src n r S H data sets pre
  have arg := bitData_iff.mp data
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ T, y = masks T ∧ Refinement (Cap.rowSpace (H i)) (S i) T) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair (bitData_iff.mp sets)) fun _ a ↦ ?_
    obtain ⟨T,out,ok⟩ := refineCode (H := H) (S := S) a.fst a.snd
      (fun i ↦ ⟨(pre i).1,(pre i).2.1⟩)
    exact ⟨_,out,fun i ↦ ⟨T i,rfl,ok i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose T eq fine using spec
  have enc : Binary src (fun i ↦ masks (T i)) := actCongr code eq
  have good i := refines _ (pre i).1 (pre i).2.1 (fine i)
  have run := attempt h k (S := T) (H := H) data (bitData_iff.mpr enc)
    (fun i ↦ ⟨(good i).1,(good i).2.1,(pre i).2.2⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  refine bitRun_iff.mpr (out.result fun i ↦ ?_)
  rcases ok i with ⟨fail,no⟩|yes
  · refine .inl ⟨fun cov ↦ fail ?_,no⟩
    obtain ⟨W,dist,view⟩ := cov
    exact ⟨W,dist,(good i).2.2 W view⟩
  exact .inr yes

private theorem other (flip : PromisingDual) (h k : ℕ) {Ω : Type} {src : Ω → Value}
    {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (input : BitData src (fun i ↦ RecoverRegular.capSource (H i)))
    (sets : BitData src (fun i ↦ masks (S i)))
    (pre : ∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
      Cap.rho (Cap.rowSpace (H i)) ≤ h ∧ covering (dual (Cap.rowSpace (H i))) (S i) k) :
    Procedure src (fun i ↦ nearby h k _ (Cap.rowSpace (H i))) := by
  have arg := bitData_iff.mp input
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ K : Matrix (Fin (n i)) (Fin (n i)) ℤ, y = OddPivot.input K ∧
        Cap.rowSpace K = dual (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ a ↦ ?_
    obtain ⟨K,out,eq⟩ := dualInput (H := H) a
    exact ⟨_,out,fun i ↦ ⟨K i,rfl,eq i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose K eq valid using spec
  have enc : Binary src (fun i ↦ OddPivot.input (K i)) := actCongr code eq
  have run := coarse h k (H := K) (S := S) (bitData_iff.mpr (arg.fst.pair enc)) sets
    (fun i ↦ by
      rw [valid,Cap.rho_dual]
      exact ⟨(pre i).1,flip _ (pre i).2.1,(pre i).2.2.1⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  refine out.result fun i ↦ ?_
  have claim := ok i
  rw [valid] at claim
  rcases claim with ⟨fail,_⟩|⟨X,z,dist,given,yes⟩
  · exact (fail (pre i).2.2.2).elim
  exact ⟨true,X,z,dist,given,yes⟩

theorem bothOf (flip : PromisingDual) : Both := by
  intro h k Ω src n r S H input sets pre
  have run := coarse h k (H := H) (S := S) input sets
    (fun i ↦ ⟨(pre i).1,(pre i).2.1,(pre i).2.2.1⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  have shape (i) : ∃ (b : Bool) (z : Value), y i = .pair (.bit b) z := by
    rcases ok i with ⟨_,no⟩|⟨_,_,_,_,yes⟩
    · exact ⟨false,_,no⟩
    exact ⟨true,_,yes⟩
  choose b z read using shape
  have pair := out.congr read
  apply bitRun_iff.mpr
  refine Procedure.branch (C := fun i ↦ b i = true) (pair.fst.congr fun _ ↦ by simp) ?_ ?_
  · have no : Binary src (fun _ ↦ .bit false) := Act.bool (bitData_iff.mp input).fst.fst false
    refine ((no.pair pair.snd).pull Subtype.val).result fun i ↦ ?_
    have claim := ok i.val
    rw [read,i.property] at claim
    rcases claim with ⟨_,bad⟩|⟨X,v,dist,given,yes⟩
    · simp [noResult] at bad
    exact ⟨false,X,v,dist,given,congrArg _ (Value.pair.inj yes).2⟩
  let π := fun i : {i // ¬ b i = true} ↦ i.val
  refine other flip h k (H := fun i ↦ H (π i)) (S := fun i ↦ S (π i))
    (bitData_iff.mpr ((bitData_iff.mp input).pull π))
    (bitData_iff.mpr ((bitData_iff.mp sets).pull π)) fun i ↦ ?_
  refine ⟨(pre _).1,(pre _).2.1,(pre _).2.2.1,(pre _).2.2.2.resolve_left ?_⟩
  have claim := ok i.val
  rw [read,Bool.eq_false_iff.mpr i.property] at claim
  rcases claim with fail|⟨_,_,_,_,bad⟩
  · exact fail.1
  simp [withResult] at bad

end GroupOptimization.GeneralDeltaIP.Shore
