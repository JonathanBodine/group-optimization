import GeneralDeltaIP.SlotRequest.Results
import GeneralDeltaIP.SlotBatch.Results

/-! # An exact solver for two trials per slot and any fixed number of groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem vacuous {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m)
    (zero : ¬ 0 < s) :
    reply g T (withResult (.pair (data T false) (data T false))) := by
  let b := fun _ : Fin s ↦ false
  let x := fun (_ : Fin s) (_ : Fin m) ↦ (0 : Bits r)
  have out (i : Fin s) : False := zero ((Nat.zero_le _).trans_lt i.isLt)
  refine .inr ⟨b,x,⟨fun i ↦ (out i).elim,fun i ↦ (out i).elim⟩,?_⟩
  have eq (u v : Fin s → Value) : Value.vec s u = Value.vec s v :=
    congrArg (Value.vec s) (funext fun i ↦ (out i).elim)
  exact congrArg withResult (congrArg₂ Value.pair (eq _ _) (eq _ _))

theorem program : Program := by
  intro k
  apply finishRequest
  intro Ω src s r n m g T hm arg
  have first := arg.snd.snd.snd.fst
  have test : Binary src (fun i ↦ .bit (decide (0 < s i))) :=
    Binary.map arg.fst first fun E h ↦ (Run.zero E).lt h.len
  refine Procedure.branch (C := fun i ↦ 0 < s i) test ?_ ?_
  · exact runAll (Ω := {i // 0 < s i}) (g := fun i ↦ g i.val)
      (T := fun i ↦ T i.val) (fun i ↦ i.property) (fun i ↦ hm i.val) (arg.pull Subtype.val)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst.fst true
  exact ((yes.pair (first.pair first)).pull Subtype.val).result fun i ↦ vacuous _ _ i.property

end GroupOptimization.GeneralDeltaIP.PathSlots
