import GeneralDeltaChallenges.RecoverRegular
import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.SignFinish.Results

/-! # Exact regular recovery and extraction of totally unimodular witnesses -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private theorem exactProcedure {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ output (space (A i)) 0 0) := by
  have test := SignTable.answerCode (A := A) arg
  have data := Binary.map arg.fst arg.snd fun _ h ↦ tableCode (A := A) h.fst h.snd
  refine Procedure.branch (C := fun i ↦ Regular (space (A i))) test.fst ?_ ?_
  · have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    refine ((yes.pair data).pull Subtype.val).result fun i ↦ .inr ⟨table (A i.val),?_,rfl⟩
    rw [close,(sweep _).2,codimSum_self]
    exact ⟨i.property,le_rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨fun h ↦ i.property ?_,rfl⟩
  exact regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((regularDistance_le_regularCost _).trans h))

theorem exact_ok : Exact := by
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp
    (exactProcedure (A := SignTable.Request.A) arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,h,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,h,s,steps,bits,ok ⟨r,n,A⟩⟩

private theorem readMatrix {b k n : ℕ} {U : Space n} {y : Value}
    (near : regularDistance U ≤ b) (ans : output U (2*b) k y) :
    ∃ B, close U k B ∧ y = withResult (matrix B) := by
  exact ans.resolve_left fun miss ↦ miss.1
    ((regularCost_le_twice_regularDistance U).trans (Nat.mul_le_mul_left 2 near))

theorem readTU : ReadTU := by
  intro b k solve
  let Ω := {i : SignTable.Request // regularDistance (space i.A) ≤ b}
  let src := fun i : Ω ↦ i.val.data
  let dim := fun i : Ω ↦ i.val.dim
  have arg : Binary src src := Act.arg _ rfl
  have rows : Binary src (fun i ↦ .idx i.val.r) :=
    Binary.map arg.fst arg.snd.snd fun _ h ↦ h.len
  have bound := (indexBound rows).add (indexBound arg.snd.fst)
  obtain ⟨_,_,_,run⟩ := solve
  obtain ⟨y,code,ans⟩ := subroutine arg bound fun i ↦ run i.val.A
  choose B near eq using fun i : Ω ↦ readMatrix i.property (ans i)
  have mat := ((show Binary src y from code).congr eq).snd
  have out := (SignTable.answerCode (A := B) (arg.fst.pair (arg.snd.fst.pair mat))).snd
  have time : Time dim (fun i ↦ size (src i)) :=
    SignTable.sourceTime (A := fun i : Ω ↦ i.val.A) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
      (Small.base.mono fun _ ↦ Nat.le_add_left ..)
  have words : Time dim (fun i ↦ (src i).words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make dim src words) (fun i ↦ .integerMatrix (SignTable.witness (B i))) :=
    out.rescale time
  obtain ⟨q,d,e,exec⟩ := Act.finish active
    (accept := fun i z ↦ z = .integerMatrix (SignTable.witness (B i))) (fun _ ↦ rfl)
  refine ⟨q,d,e,fun {r n} A h ↦ ?_⟩
  let i : Ω := ⟨⟨r,n,A⟩,h⟩
  obtain ⟨t,v,step,state,steps,bits,rfl⟩ := exec i
  have good := (SignTable.witness_ok (B i)).mp (near i).1
  refine ⟨t,_,step,state,steps,bits,_,SignTable.witness (B i),?_,?_,rfl⟩
  · rw [good.2.2]
    exact good
  rw [good.2.2]
  exact (distance_le_codimSum _ _).trans (near i).2

theorem explicitOfRecovery : ExplicitOfRecovery :=
  fun recover a ↦ readTU a _ (recover (2*a))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
