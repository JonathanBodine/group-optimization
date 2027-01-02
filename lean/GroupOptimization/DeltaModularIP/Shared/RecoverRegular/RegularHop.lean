import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularTakeLeast
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularTerminal

/-! # Combining three ways of finding a terminal comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem takeLeast :
    ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {A : ∀ i, Mat (n i)},
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, permitted (space (A i)) b) →
      BitRun src (fun i ↦ hop (space (A i)) b h) := takeLeastOfCut takeCut

private theorem unpack {n : ℕ} {U : Space n} {P : Prop} {v : Value} {k : ℕ}
    (ans : (P ∧ v = noResult) ∨ ∃ C, close U k C ∧ v = withResult (matrix C)) :
    ∃ (ok : Bool) (z : Value), v = .pair (.bit ok) z ∧
      (ok = false → P) ∧ (ok = true → ∃ C, close U k C ∧ z = matrix C) := by
  rcases ans with ⟨no,rfl⟩|⟨B,good,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨B,good,rfl⟩⟩

private theorem afterShortcut (search : Search b h)
    (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (past : ∀ i, ¬ either (space (A i)) (b+1)) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  obtain ⟨_,_,_,run⟩ := search
  obtain ⟨v,out,ok⟩ := subroutine arg (indexBound arg.snd.fst) fun i ↦ run (A i)
  choose t z eq fail got using fun i ↦ unpack (ok i)
  have val := (show Binary src v from out).congr eq
  refine Procedure.branch (C := fun i ↦ t i = true) (val.fst.congr fun _ ↦ by simp) ?_ ?_
  · let l := fun i : {i // t i = true} ↦ i.val
    choose C good enc using fun i : {i // t i = true} ↦ got i.val i.property
    exact finishHop (arg.pull l) ((val.snd.pull l).congr enc) good
  exact takeLeast (arg.pull Subtype.val).finish
    fun i ↦ ⟨fail _ (Bool.eq_false_iff.mpr i.property),past i.val⟩

private theorem hopProgram (search : Search b h)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  obtain ⟨_,_,_,run⟩ := terminal_ok (b+1)
  have bound := indexBound arg.snd.fst
  obtain ⟨v,out,ok⟩ := subroutine arg (bound.add bound) fun i ↦ run (A i)
  choose t z eq fail got using fun i ↦ unpack (ok i)
  have val := (show Binary src v from out).congr eq
  refine Procedure.branch (C := fun i ↦ t i = true) (val.fst.congr fun _ ↦ by simp) ?_ ?_
  · let l := fun i : {i // t i = true} ↦ i.val
    choose C good enc using fun i : {i // t i = true} ↦ got i.val i.property
    have big : max (RecoverGraph.limit (b+1)) 10 ≤ terminal (b+1) h :=
      max_le_max le_rfl (le_max_left ..)
    exact finishHop (arg.pull l) ((val.snd.pull l).congr enc)
      fun i ↦ ⟨(good i).1,(good i).2.trans big⟩
  exact afterShortcut search (arg.pull Subtype.val)
    fun i ↦ fail _ (Bool.eq_false_iff.mpr i.property)

private structure Request where
  n : ℕ
  A : Mat n

private def Request.data (i : Request) := SignTable.source i.A

theorem hopOfSearch :
    ∀ b h, Search b h → Hop b h := by
  intro b h search
  have arg : Binary Request.data Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (hopProgram (A := Request.A) search arg)
  have time : Time Request.n (fun i ↦ size i.data) :=
    SignTable.sourceTime (A := Request.A) Small.base Small.base
  have words : Time Request.n (fun i ↦ i.data.words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.n Request.data words) y := code.rescale time
  obtain ⟨q,a,c,run⟩ := Act.finish active ok
  exact ⟨q,a,c,fun {_} A ↦ run ⟨_,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
