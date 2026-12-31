import GeneralDeltaIP.RegularBoth.Results

/-! # Using a selected region and maintaining a regular exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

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

end GroupOptimization.GeneralDeltaIP.RecoverRegular
