import GeneralDeltaIP.PathFromSlots.Results
import GeneralDeltaIP.PathRequest.Results

/-! # Calling the two-option solver and building the completed chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

theorem readSlots {y : Value} (h : PathSlots.reply (groups P) (tests D P) y) :
    ∃ (a : Bool) (v : Value), y = .pair (.bit a) v ∧ (a = false → ¬ possible D P) ∧
      (a = true → ∃ x t, solution D P (paint D P x) ∧ v = .pair t (PathSlots.positions x)) := by
  rcases h with ⟨bad,rfl⟩|⟨b,x,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ h ↦ bad (supply h),fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨x,_,assemble ok,rfl⟩⟩

theorem afterSlots : AfterSlots := by
  intro all k p
  apply finishRequest
  intro Ω src r n D P arg
  have data := Binary.map arg.fst.fst arg fun _ h ↦ testsCode (D := D) (P := P) h
  have row := indexBound data.snd.fst.fst
  have col := indexBound data.snd.fst.snd
  have len : Binary src (fun i ↦ .idx (1+(n i+n i))) :=
    Binary.map data.fst data.snd.snd.fst fun _ h ↦ h.len
  have bound := ((row.add row).add col).add (indexBound len)
  obtain ⟨_,_,_,run⟩ := all (1+(k+k))
  obtain ⟨v,dat,ans⟩ := subroutine data bound fun i ↦
    run (groups (P i)) (tests (D i) (P i)) (by omega)
  choose a z eq no yes using fun i ↦ readSlots (D := D i) (P := P i) (ans i)
  have raw := (show Binary src v from dat).congr eq
  refine Procedure.branch (C := fun i ↦ a i = true) (raw.fst.congr (fun _ ↦ by simp)) ?_ ?_
  · choose x t good enc using fun i : {i // a i = true} ↦ yes i.val i.property
    have pos := ((raw.snd.pull Subtype.val).congr enc).snd
    have mat := Binary.map (arg.fst.fst.pull Subtype.val)
      ((arg.pull Subtype.val).pair pos) fun _ h ↦ paintCode (x := x) h.fst h.snd
    have hit : Binary src (fun _ ↦ .bit true) := Act.bool len true
    exact ((hit.pull Subtype.val).pair mat).result fun i ↦ .inr ⟨_,good i,rfl⟩
  have miss : Binary src (fun _ ↦ .bit false) := Act.bool len false
  exact ((miss.pair miss).pull Subtype.val).result fun i ↦
    .inl ⟨no _ (Bool.eq_false_iff.mpr i.property),rfl⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
