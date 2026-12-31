import GeneralDeltaIP.PortBlockProgram.Align
import GeneralDeltaIP.PortTagged.Results
import GeneralDeltaIP.PortTabulate.Results
import GeneralDeltaIP.PortSignCode.Results
import GeneralDeltaIP.PortReaderCode.Results

/-! # Recovering both sets of rows without supplied markers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program

private theorem reduceCode {Ω : Type} {src : Ω → Value} {n q : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (dim : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ .integerMatrix (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) = 1) :
    ∃ A : ∀ i, Data (overQ (H i)).rank (n i),
      Binary src (fun i ↦ matrix (A i)) ∧ ∀ i, space (A i) = modTwo (Cap.rowSpace (H i)) := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ A : Data (overQ (H i)).rank (n i), y = matrix A ∧ space A = modTwo (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct seed (dim.pair data) fun _ input ↦ ?_
    obtain ⟨A,out,ok⟩ := RecoverRegular.saturatedCode 1 (H := H) input
      (fun i ↦ Cap.rho_le_iff.mp (cap i).le)
    exact ⟨_,out,fun i ↦ ⟨A i,rfl,ok i⟩⟩
  obtain ⟨_,out,ok⟩ := run
  choose A enc eq using ok
  exact ⟨A,actCongr out enc,eq⟩

theorem align : Align := alignOf readers

theorem blockProgram : BlockProgram := by
  intro Ω src n q p U V unit size l r good
  have seed := bitData_iff.mp unit
  have dim := bitData_iff.mp size
  have left := bitData_iff.mp l
  have right := bitData_iff.mp r
  obtain ⟨A,s,sa⟩ := reduceCode (H := U) seed dim left (fun i ↦ (good i).1.2.1)
  obtain ⟨B,t,sb⟩ := reduceCode (H := V) seed dim right (fun i ↦ (good i).1.2.2.1)
  let T := fun i ↦ makeTable (A i) (B i)
  let J := fun i ↦ signTable (T i)
  have tab : Binary src (fun i ↦ encoded (T i)) :=
    Binary.map seed (dim.pair (s.pair t)) fun _ h ↦ tabulate (A := A) (B := B) h.fst h.snd.fst h.snd.snd
  have data := bitData_iff.mp (signCode (A := T) unit size (bitData_iff.mpr tab))
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ D : Board (Fin (n i)) (keys (A i)).card, y = boardData D ∧
        realizes D (Cap.rowSpace (U i)) (Cap.rowSpace (V i))) := by
    refine Gain.Reading.Core.chooseAct seed (data.pair (left.pair right)) fun _ h ↦ ?_
    obtain ⟨D,out,ok⟩ := align (A := J) (U := U) (V := V) h.fst h.snd.fst h.snd.snd (fun i ↦ by
      obtain ⟨val,spans,reg⟩ := canonical (A i) (B i)
        (by rw [sa,sb]; exact (good i).2)
      obtain ⟨tu,red⟩ := signTableOK (T i) val reg
      refine ⟨tu,?_,(good i).1,?_⟩
      · rw [show (J i).reduce = T i from red]; exact val
      rw [show (J i).reduce = T i from red,← sa,← sb]
      exact spans)
    exact ⟨_,out,fun i ↦ ⟨D i,rfl,ok i⟩⟩
  obtain ⟨_,out,spec⟩ := run
  choose D enc ok using spec
  refine ⟨_,D,bitData_iff.mpr (actCongr out enc),fun i ↦ ⟨?_,ok i⟩⟩
  simpa using card_le_univ (keys (A i))

end GroupOptimization.GeneralDeltaIP.PortChart
