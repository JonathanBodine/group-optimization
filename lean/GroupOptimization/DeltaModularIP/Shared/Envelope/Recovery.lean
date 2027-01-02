import GroupOptimization.DeltaModularIP.Shared.Envelope.Enumerate
import GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignStages

/-! # Running a recovery program on every candidate extension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

open Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem families (b : ℕ) (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin (r i+b)) (Fin (n i)) (ZMod 2)),
      Binary src (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
      (∀ i j, Binary.codimSum (space (A i)) (space (F i j)) ≤ b) ∧
      ∀ i, RecoverGraph.near (space (A i)) b →
        ∃ j, contains (space (F i j)) (b + 12 * 2^b) := by
  have trial : Computes (binaryEnv src) fun i y ↦
      ∃ (l : ℕ) (F : Fin l → Matrix (Fin (r i+b)) (Fin (n i)) (ZMod 2)),
        y = .vec l (fun j ↦ matrix (F j)) ∧
        (∀ j, Binary.codimSum (space (A i)) (space (F j)) ≤ b) ∧
        (RecoverGraph.near (space (A i)) b →
          ∃ j, contains (space (F j)) (b + 12 * 2^b)) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ h ↦ ?_
    obtain ⟨l,F,data,bound,covers⟩ := listCode b (A := A) h.fst h.snd
    exact ⟨_,data,fun i ↦ ⟨l i,F i,rfl,fun j ↦ (bound i j).2,covers i⟩⟩
  obtain ⟨y,code,ok⟩ := trial
  choose l F eq bound covers using ok
  exact ⟨l,F,actCongr code eq,bound,covers⟩

theorem runAll {l m : Ω → ℕ}
    {F : ∀ i, Fin (l i) → Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    (t k : ℕ) (solve : SolveAt t k) (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (data : Binary src (fun i ↦ .vec (l i) fun j ↦ matrix (F i j))) :
    ∃ v : ∀ i, Fin (l i) → Value, Binary src (fun i ↦ .vec (l i) (v i)) ∧
      ∀ i j, reply (space (F i j)) t k (v i j) := by
  have len : Binary src (fun i ↦ .idx (l i)) := Binary.map arg.fst data fun _ h ↦ h.len
  refine Procedure.tab (p := fun i j ↦ reply (space (F i j)) t k) len ?_
  let init := Binary.arg (fun i : Machine.Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
  have seed := init.fst.seq (arg.fst.pull Sigma.fst)
  have width := init.fst.seq (arg.snd.fst.pull Sigma.fst)
  have child := Binary.map seed ((init.fst.seq (data.pull Sigma.fst)).pair init.snd)
    fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  have height : Binary _ (fun i : Machine.Steps l ↦ .idx (m i.1)) :=
    Binary.map seed child fun _ h ↦ h.len
  obtain ⟨_,_,_,run⟩ := solve
  apply Procedure.iff_binary.mpr
  exact subroutine (seed.pair (width.pair child))
    ((indexBound height).add (indexBound width)) fun i ↦ run (F i.1 i.2)

theorem tryAll {b t k : ℕ} (budget : b + 12 * 2^b ≤ t) (solve : SolveAt t k)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ RecoverGraph.output (space (A i)) b (b+k)) := by
  obtain ⟨l,F,data,bound,covers⟩ := families b arg
  obtain ⟨v,result,ok⟩ := runAll t k solve arg data
  refine collect (R := fun i j ↦ contains (space (F i j)) t) arg.fst result ?_ ?_
  · intro i j
    rcases ok i j with bad | ⟨_,⟨p,a,c,near,rfl⟩,eq⟩
    · exact Or.inl bad
    refine Or.inr ⟨_,Or.inr ⟨p,a,c,?_,rfl⟩,eq⟩
    exact (Binary.codimSum_triangle _ _ _).trans (Nat.add_le_add (bound i j) near)
  intro i none
  refine Or.inl ⟨fun close ↦ ?_,rfl⟩
  obtain ⟨j,Y,graph,le,dim⟩ := covers i close
  exact none j ⟨Y,graph,le,dim.trans (Nat.add_le_add_left budget _)⟩

theorem reduction :
    ∀ b t k, b + 12 * 2^b ≤ t → SolveAt t k → RecoverGraph.At b (b+k) := by
  intro b t k budget solve
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp
    (tryAll (A := SignTable.Request.A) budget solve arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,h,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,h,s,steps,bits,ok ⟨r,n,A⟩⟩

theorem afterExtension :
    (∀ b, SolveAt (RecoverGraph.z b) (RecoverGraph.z b + 2 * RecoverGraph.groups b)) →
      RecoverGraph.Recovery := by
  intro solve b
  have prog := reduction b _ _ (show b + 12 * 2^b ≤ RecoverGraph.z b from Nat.le_add_right ..)
    (solve b)
  obtain ⟨q,d,e,run⟩ := prog
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,h,s,steps,bits,answer⟩ := run A
  refine ⟨time,v,h,s,steps,bits,?_⟩
  rcases answer with no | ⟨p,a,c,cost,eq⟩
  · exact Or.inl no
  exact Or.inr ⟨p,a,c,cost.trans (by unfold RecoverGraph.limit; omega),eq⟩

end GroupOptimization.DeltaModularIP.Shared.Envelope

end
