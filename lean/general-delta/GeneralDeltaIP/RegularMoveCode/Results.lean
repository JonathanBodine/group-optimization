import GeneralDeltaIP.RegularSmaller.Results

/-! # Testing the two restrictions for regularity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem flipMask (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .mask (S i)ᶜ) := by
  refine Binary.map arg.fst mask fun _ h ↦ h.len.mask fun _ l j ↦ ?_
  exact ((h.pull l).mem j).neg.iff fun _ ↦ mem_compl.symm

theorem restMask (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .mask (Y i \ S i)) := by
  refine Binary.map arg.fst.fst (arg.snd.pair mask) fun _ h ↦ h.fst.len.mask fun _ l j ↦ ?_
  exact (((h.fst.pull l).mem j).conj ((h.snd.pull l).mem j).neg).iff fun _ ↦ mem_sdiff.symm

theorem downBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ matrix (down (A i) (S i))) :=
  Binary.map arg.fst (arg.snd.snd.pair mask) fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).2

theorem upBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ matrix (up (A i) (S i))) :=
  Binary.map arg.fst (arg.snd.snd.pair mask) fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).1

theorem combineBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (left : Binary src (fun i ↦ matrix (B i))) (right : Binary src (fun i ↦ matrix (C i))) :
    Binary src (fun i ↦ matrix (combine (B i) (C i))) :=
  Binary.map arg.fst (left.pair right) fun _ x ↦ combineCode (B := B) (C := C) x.fst x.snd

theorem regularBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mat : Binary src (fun i ↦ matrix (B i))) :
    Binary src (fun i ↦ .bit (decide (Regular (space (B i))))) :=
  (SignTable.answerCode (A := B) (arg.fst.pair (arg.snd.fst.pair mat))).fst

theorem clearBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .bit (decide (clear (space (A i)) (S i)))) := by
  have p := regularBinary arg (upBinary arg mask)
  have q := regularBinary arg (downBinary arg mask)
  refine Binary.map arg.fst (p.pair q) fun _ x ↦ (x.fst.conj x.snd).iff fun i ↦ ?_
  rw [clear,(shoreMatrices _ _).1,(shoreMatrices _ _).2]

theorem shortBinary (c : ℕ) (arg : Binary src (fun i ↦ query (A i) (Y i))) :
    Binary src (fun i ↦ .bit (decide ((Y i).card ≤ c))) := by
  exact Binary.map arg.fst.fst arg.snd fun E x ↦ x.card.le (Run.const E c)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
