import GeneralDeltaIP.SignRegular.Results
import GeneralDeltaIP.SignLoop.Results

/-! # Signing and recognizing arbitrary binary presentations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem witness_ok : Witness := witness_ok_of signing

theorem outputCode (arg : Binary src (fun i ↦ source (A i))) :
    Binary src (fun i ↦ output (A i)) := by
  have signedMat := signedCode arg.fst arg.snd.fst arg.snd.snd
  have check := testTU arg.snd.fst signedMat
  refine ((check.congr (z := fun i ↦ .bit (decide (Signable (A i)))) ?_).pair signedMat)
  intro i
  simp only [(signing (A i)).2.2]

theorem answerCode (arg : Binary src (fun i ↦ source (A i))) :
    Binary src (fun i ↦ answer (A i)) := by
  have rows : Binary src (fun i ↦ BinaryCode.matrix (BinaryCode.basis (A i))) :=
    Binary.map arg.fst arg.snd fun _ h ↦ (BinaryCode.basisCode h.fst h.snd).2.2
  have h := outputCode (A := fun i ↦ BinaryCode.basis (A i))
    (arg.fst.pair (arg.snd.fst.pair rows))
  refine h.congr fun i ↦ ?_
  simp only [output,answer,witness,atBasis (A i)]

structure Request where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) (ZMod 2)

def Request.dim (u : Request) := u.r + u.n
def Request.data (u : Request) := source u.A

theorem finish {y : Request → Value} (code : Binary Request.data y) :
    ∃ (q : ICode) (d e : ℕ), ∀ u : Request,
      Runs q d e u.dim u.data (fun z ↦ z = y u) := by
  have time : Time Request.dim (fun u ↦ size u.data) :=
    sourceTime (A := Request.A) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
      (Small.base.mono fun _ ↦ Nat.le_add_left ..)
  have words : Time Request.dim (fun u ↦ u.data.words) :=
    time.mono fun _ ↦ Nat.le_add_right ..
  have proc : Certificates.Act (Certificates.make Request.dim Request.data words) y :=
    code.rescale time
  exact Certificates.Act.finish proc (accept := fun u z ↦ z = y u) (fun _ ↦ rfl)

theorem program : Program := by
  have arg : Binary Request.data Request.data := Certificates.Act.arg _ rfl
  obtain ⟨q,d,e,run⟩ := finish (outputCode (A := Request.A) arg)
  exact ⟨q,d,e,fun {_ _} A ↦ run ⟨_,_,A⟩⟩

theorem recognition : Recognition := by
  have arg : Binary Request.data Request.data := Certificates.Act.arg _ rfl
  obtain ⟨q,d,e,run⟩ := finish (answerCode (A := Request.A) arg)
  exact ⟨q,d,e,fun {_ _} A ↦ run ⟨_,_,A⟩⟩

end GroupOptimization.GeneralDeltaIP.SignTable
