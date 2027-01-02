import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularBoth
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularHop
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularSelect

/-! # Search using one decreasing sequence of active regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

private theorem unpack {n : ℕ} {U : Space n} {Y : Finset (Fin n)} {v : Value}
    (ans : chosen U b h Y v) :
    ∃ (ok : Bool) (z : Value), v = .pair (.bit ok) z ∧
      (ok = false → stuck U b) ∧
      (ok = true → ∃ S, ∃ B : Mat n, narrow U (width (b+1)) Y S ∧
        piece U S (h + order U S) (space B) ∧ z = .pair (.mask S) (matrix B)) := by
  rcases ans with ⟨no,rfl⟩|⟨S,B,good,p,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨S,B,good,p,rfl⟩⟩

private theorem longMove (solve : Smaller b h) (sel : Selector b h)
    (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (hr : ∀ i, ready (space (A i)) b (Y i))
    (hs : ∀ i, 6*width (b+1) < (Y i).card) :
    Procedure src (fun i ↦ move (space (A i)) b h (Y i)) := by
  obtain ⟨_,_,_,run⟩ := sel
  obtain ⟨v,out,ok⟩ := subroutine arg (indexBound arg.fst.snd.fst)
    fun i ↦ run (A i) (Y i) ⟨hr i,hs i⟩
  choose t z eq fail got using fun i ↦ unpack (ok i)
  have val := (show Binary src v from out).congr eq
  refine Procedure.branch (C := fun i ↦ t i = true) (val.fst.congr fun _ ↦ by simp) ?_ ?_
  · let l := fun i : {i // t i = true} ↦ i.val
    choose S B hn hp enc using fun i : {i // t i = true} ↦ got i.val i.property
    have pair := (val.snd.pull l).congr enc
    exact chosenMove (A := fun i ↦ A (l i)) (Y := fun i ↦ Y (l i)) (S := S) (B := B)
      solve (arg.pull l) pair.fst pair.snd (fun i ↦ hr (l i)) hn hp
  exact stopMove (arg.fst.pull Subtype.val) fun i ↦ fail _ (Bool.eq_false_iff.mpr i.property)

theorem advanceStep :
    ∀ b h, Smaller b h → Selector b h → Advance b h := by
  intro b h solve sel
  apply finishRequest
  intro Ω src n A Y arg hr
  let D := fun i ↦ (Y i).card ≤ 6*width (b+1)
  refine Procedure.branch (C := D) (shortBinary (6*width (b+1)) arg) ?_ ?_
  · have mat := downBinary arg.fst (flipMask arg.fst arg.snd)
    exact finishMove (arg.fst.pull Subtype.val) (mat.pull Subtype.val)
      fun i ↦ tinyRegion (hr i.val) i.property
  let l := fun i : {i // ¬ D i} ↦ i.val
  exact longMove (A := fun i ↦ A (l i)) (Y := fun i ↦ Y (l i)) solve sel (arg.pull l)
    (fun i ↦ hr (l i)) (fun i ↦ Nat.lt_of_not_ge i.property)

theorem searchOfLower :
    ∀ b h, At b h → Search b h := by
  intro b h step
  have small := smallerStep b h step
  exact searchStep b h (advanceStep b h small (selectStep b h small))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Constructive regular comparison without a supplied witness -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem recoveryStep :
    ∀ b, At b (budget b) → At (b+1) (budget (b+1)) := by
  intro b ih
  rw [budget]
  exact iterateHop b _ (hopOfSearch b _ (searchOfLower b _ ih))

theorem recovery : Recovery := by
  intro b
  induction b with
  | zero => exact exact_ok
  | succ b ih => exact recoveryStep b ih

theorem explicit_ok : Explicit := explicitOfRecovery recovery

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
