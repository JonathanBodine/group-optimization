import GeneralDeltaIP.PathMachine.Results
import GeneralDeltaIP.PathRead.Results
import GeneralDeltaIP.PathEndpoints.Results
import GeneralDeltaIP.PathSigning.Results
import GeneralDeltaIP.SignFinish.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Decoding witnesses of binary tree-path recognition -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TreePaths Polyhedra
open TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

private def recorded {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Value) :=
  ∃ z, y = .pair (.bit (decide (IsPath A))) z ∧
    (IsPath A → ∃ (T : TreeEdges r) (P : ColumnPairs r n), T.Tree ∧
      (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A ∧ z = numbers (endpoints T P))

private theorem record {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (o : TreePaths.Output)
    (ok : witness (SignTable.signed A) o) :
    recorded A (.pair (.bit (o.1.headD false)) (numbers o.2)) := by
  rcases ok with ⟨no,h⟩ | ⟨T,P,tree,eq,rfl⟩
  · have bad : ¬ IsPath A := fun p ↦ no ((pathSigning A).mp p)
    exact ⟨_,by rw [h,decide_eq_false bad],fun p ↦ (bad p).elim⟩
  have yes := (pathSigning A).mpr ⟨T,P,tree,eq⟩
  exact ⟨_,by rw [decide_eq_true yes]; rfl,
    fun _ ↦ ⟨T,P,tree,by rw [eq,(SignTable.signing A).1],rfl⟩⟩

private theorem runCode (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ recorded (A i)) := by
  have signed := SignTable.signedCode arg.fst arg.snd.fst arg.snd.snd
  apply Procedure.iff_binary.mpr
  refine Gain.Reading.Core.chooseAct (E := binaryEnv src) arg.fst
    (arg.snd.fst.pair signed) fun F data ↦ ?_
  have entries (i j k) : Polyhedra.Ternary (SignTable.signed (A i) j k) := by
    have h := abs_le.mp ((SignTable.signing (A i)).2.1 j k)
    unfold Polyhedra.Ternary
    omega
  obtain ⟨o,word,ok⟩ := machine data.fst data.snd entries
  obtain ⟨flag,coords⟩ := readOutput word
  exact ⟨_,flag.both coords,fun i ↦ record (A i) (o i) (ok i)⟩

private theorem decode (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ valid (A i)) := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (runCode arg)
  choose z hz witness using ok
  have raw := code.congr hz
  refine Procedure.branch (C := fun i ↦ IsPath (A i)) raw.fst ?_ ?_
  · choose T P tree eq data using fun i : {i // IsPath (A i)} ↦ witness i.val i.property
    have payload := (raw.snd.pull Subtype.val).congr data
    have rows : Binary src (fun i ↦ .idx (r i)) := Binary.map arg.fst arg.snd.snd fun _ h ↦ h.len
    have dims := (rows.pair arg.snd.fst).pull (fun i : {i // IsPath (A i)} ↦ i.val)
    have out := Binary.map (arg.fst.pull Subtype.val) (dims.pair payload) fun _ h ↦
      endpoints_ok (T := T) (P := P) h.fst.fst h.fst.snd h.snd
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    exact ((yes.pull Subtype.val).pair out).result fun i ↦ .inr ⟨T i,P i,tree i,eq i,rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨i.property,rfl⟩

theorem realize : Realize := by
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (decode (A := SignTable.Request.A) arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨t,_,h,s,time,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.GeneralDeltaIP.PathTest
