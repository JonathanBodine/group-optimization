import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularEncoding

/-! # Handling a cut with irregular restrictions on both sides -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem finishMove (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mat : Binary src (fun i ↦ matrix (B i)))
    (ok : ∀ i, close (space (A i)) (terminal (b+1) h) (B i)) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  exact (yes.pair (yes.pair mat)).result fun i ↦ .inl ⟨_,.inr ⟨_,ok i,rfl⟩,rfl⟩

theorem stopMove (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (ok : ∀ i, stuck (space (A i)) b) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact (yes.pair (no.pair no)).result fun i ↦ .inl ⟨_,.inl ⟨ok i,rfl⟩,rfl⟩

private theorem unpack {n : ℕ} {U : Space n} {S : Finset (Fin n)} {v : Value}
    (ans : tries U b h S v) :
    ∃ (ok : Bool) (z : Value), v = .pair (.bit ok) z ∧
      (ok = false → ¬ cheap U b S) ∧
      (ok = true → ∃ B : Mat n, piece U S (h + order U S) (space B) ∧ z = matrix B) := by
  rcases ans with ⟨no,rfl⟩|⟨B,good,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨B,good,rfl⟩⟩

private theorem pieceCode (solve : Smaller b h)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) (mask : Binary src (fun i ↦ .mask (S i)))
    (opp : ∀ i, ¬ clear (space (A i)) (S i)ᶜ) :
    ∃ (D : Ω → Prop) (B : ∀ i : {i // D i}, Mat (n i.val)),
      Binary src (fun i ↦ .bit (decide (D i))) ∧
      Binary (src ∘ Subtype.val) (fun i ↦ matrix (B i)) ∧
      (∀ i, piece (space (A i.val)) (S i.val) (h + order (space (A i.val)) (S i.val)) (space (B i))) ∧
      ∀ i, ¬ D i → stuck (space (A i)) b := by
  obtain ⟨_,_,_,run⟩ := solve
  obtain ⟨v,out,ok⟩ := subroutine (arg.pair mask) (indexBound arg.snd.fst)
    fun i ↦ run (A i) (S i) trivial
  choose t z eq failed good using fun i ↦ unpack (ok i)
  choose B piece enc using fun i : {i // t i = true} ↦ good i.val i.property
  have rows := (show Binary src v from out).congr eq
  exact ⟨fun i ↦ t i = true,B,rows.fst.congr fun _ ↦ by simp,(rows.snd.pull Subtype.val).congr enc,
    piece,fun i h ↦ failedShore (opp i) (failed i (Bool.eq_false_iff.mpr h))⟩

theorem bothMove (solve : Smaller b h)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) (mask : Binary src (fun i ↦ .mask (S i)))
    (cost : ∀ i, order (space (A i)) (S i) ≤ 6*width (b+1))
    (bad : ∀ i, ¬ clear (space (A i)) (S i)) (opp : ∀ i, ¬ clear (space (A i)) (S i)ᶜ) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  obtain ⟨D,B,test,mat,ok,fail⟩ := pieceCode solve arg mask opp
  refine Procedure.branch (C := D) test ?_ ?_
  · let l := fun i : {i // D i} ↦ i.val
    have input := arg.pull l
    obtain ⟨E,C,test',mat',ok',fail'⟩ := pieceCode solve input ((flipMask arg mask).pull l)
      (fun i ↦ by rw [compl_compl]; exact bad (l i))
    refine Procedure.branch (C := E) test' ?_ ?_
    · let r := fun i : {i // E i} ↦ i.val
      exact finishMove (input.pull r) (combineBinary (input.pull r) (mat.pull r) mat')
        fun i ↦ twoParts (cost (l (r i))) (ok (r i)) (ok' i)
    exact stopMove (input.pull Subtype.val) fun i ↦ fail' _ i.property
  exact stopMove (arg.pull Subtype.val) fun i ↦ fail _ i.property

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Using a selected region and maintaining a regular exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

set_option maxHeartbeats 700000 in
private theorem irregularMove (solve : Smaller b h)
    (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (mask : Binary src (fun i ↦ .mask (S i))) (mat : Binary src (fun i ↦ matrix (B i)))
    (hr : ∀ i, ready (space (A i)) b (Y i))
    (hs : ∀ i, narrow (space (A i)) (width (b+1)) (Y i) (S i))
    (ok : ∀ i, piece (space (A i)) (S i) (h + order (space (A i)) (S i)) (space (B i)))
    (opp : ∀ i, ¬ clear (space (A i)) (Y i \ S i)ᶜ) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  have rem := restMask arg mask
  let R := fun i ↦ Y i \ S i
  let D := fun i ↦ clear (space (A i)) (R i)
  refine Procedure.branch (C := D) (clearBinary arg.fst rem) ?_ ?_
  · have mid := combineBinary arg.fst mat (downBinary arg.fst rem)
    have total := combineBinary arg.fst mid (downBinary arg.fst (flipMask arg.fst arg.snd))
    exact finishMove (arg.fst.pull Subtype.val) (total.pull Subtype.val)
      fun i ↦ threeParts (hr i.val) (hs i.val) (ok i.val) i.property
  let l := fun i : {i // ¬ D i} ↦ i.val
  exact bothMove (Y := fun i ↦ Y (l i)) (A := fun i ↦ A (l i)) (S := fun i ↦ R (l i)) solve (arg.fst.pull l) (rem.pull l)
    (fun i ↦ (hs (l i)).2.2.2) (fun i ↦ i.property) (fun i ↦ opp (l i))

theorem chosenMove (solve : Smaller b h)
    (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (mask : Binary src (fun i ↦ .mask (S i))) (mat : Binary src (fun i ↦ matrix (B i)))
    (hr : ∀ i, ready (space (A i)) b (Y i))
    (hs : ∀ i, narrow (space (A i)) (width (b+1)) (Y i) (S i))
    (ok : ∀ i, piece (space (A i)) (S i) (h + order (space (A i)) (S i)) (space (B i))) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  have rem := restMask arg mask
  let D := fun i ↦ clear (space (A i)) (Y i \ S i)ᶜ
  refine Procedure.branch (C := D) (clearBinary arg.fst (flipMask arg.fst rem)) ?_ ?_
  · have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.snd.fst false
    refine ((no.pair rem).pull Subtype.val).result fun i ↦ ?_
    obtain ⟨a,c⟩ := decreaseRegion (hs i.val) i.property
    exact .inr ⟨_,a,c,rfl⟩
  let l := fun i : {i // ¬ D i} ↦ i.val
  exact irregularMove (A := fun i ↦ A (l i)) (Y := fun i ↦ Y (l i)) (S := fun i ↦ S (l i))
    solve (arg.pull l) (mask.pull l) (mat.pull l) (fun i ↦ hr (l i))
    (fun i ↦ hs (l i)) (fun i ↦ ok (l i)) (fun i ↦ i.property)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
