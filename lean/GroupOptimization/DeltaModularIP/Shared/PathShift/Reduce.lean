import GroupOptimization.DeltaModularIP.Shared.Envelope.Recovery
import GroupOptimization.DeltaModularIP.Shared.PathShift.PathSplit

/-! # Searching the bounded omissions for a feasible shifted path chart -/

namespace GroupOptimization.DeltaModularIP.Shared.PathShift

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n s : Ω → ℕ} {t k : ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

private theorem call {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    (solve : ShiftAt t k) (arg : Binary src (fun i ↦ input (F i) (R i)))
    (small : ∀ i, s i ≤ t) : Procedure src (fun i ↦ reply (F i) (R i) k) := by
  obtain ⟨_,_,_,run⟩ := solve
  have height : Binary src (fun i ↦ .idx (r i)) :=
    Binary.map arg.fst.fst arg.fst.snd.snd fun _ h ↦ h.len
  have extra : Binary src (fun i ↦ .idx (s i)) :=
    Binary.map arg.fst.fst arg.snd fun _ h ↦ h.len
  have bound := ((indexBound height).add (indexBound arg.fst.snd.fst)).add (indexBound extra)
  exact Procedure.iff_binary.mpr (subroutine arg bound fun i ↦ run (F i) (R i) (small i))

private theorem runTrials (solve : ShiftAt t k)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ Envelope.reply (space (A i)) t (t+k)) := by
  let l := fun i ↦ count (keys (A i)).card t
  let T := fun i (j : Fin (l i)) ↦ omitted (keys (A i)).card t j
  let F := fun i j ↦ rows (basis (A i)) (T i j)ᶜ
  let R := fun i j ↦ rows (basis (A i)) (T i j)
  have small (i j) : (T i j).card ≤ t :=
    Stable.smallSet_card (Stable.Numbering.fin (keys (A i)).card) t j
  have data := Binary.map arg.fst arg fun _ h ↦ trials t (A := A) h
  have len : Binary src (fun i ↦ .idx (l i)) := Binary.map arg.fst data fun _ h ↦ h.len
  have body : Procedure (fun i : Steps l ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ reply (F i.1 i.2) (R i.1 i.2) k) := by
    let init := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
    have seed := init.fst.seq (arg.fst.pull Sigma.fst)
    have child := Binary.map seed ((init.fst.seq (data.pull Sigma.fst)).pair init.snd)
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    have res := call (Ω := Steps l) (r := fun i ↦ ((T i.1 i.2)ᶜ).card)
      (s := fun i ↦ (T i.1 i.2).card) (n := fun i ↦ n i.1)
      (F := fun i ↦ F i.1 i.2) (R := fun i ↦ R i.1 i.2)
      solve child (fun i ↦ small i.1 i.2)
    exact res
  obtain ⟨v,result,ok⟩ := Procedure.tab (p := fun i j ↦ reply (F i j) (R i j) k) len body
  refine Envelope.collect (R := fun i j ↦ fits (F i j) (R i j)) arg.fst result ?_ ?_
  · intro i j
    rcases ok i j with bad | ⟨z,⟨p,a,c,near,eq⟩,ret⟩
    · exact Or.inl bad
    refine Or.inr ⟨z,Or.inr ⟨z,⟨p,a,c,?_,eq⟩,rfl⟩,ret⟩
    have cost := (split_ok (basis (A i)) (T i j)ᶜ).2
    rw [(basisResult (A i)).1,compl_compl] at cost
    exact (Binary.codimSum_triangle _ _ _).trans (Nat.add_le_add (cost.trans (small i j)) near)
  intro i none
  refine Or.inl ⟨fun contained ↦ ?_,rfl⟩
  obtain ⟨S,size,fit⟩ := chart (A i) contained
  obtain ⟨j,eq⟩ := Stable.smallSet_covers (Stable.Numbering.fin _) t Sᶜ size
  change T i j = Sᶜ at eq
  apply none j
  unfold F R
  rw [eq,compl_compl]
  exact fit

theorem reduction :
    open Finset Matrix Module Function in
    open Subdivision PathTest in
    open scoped Classical in
    ∀ t k, ShiftAt t k → Envelope.SolveAt t (t+k) := by
  intro t k solve
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (runTrials (A := SignTable.Request.A) solve arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,h,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,h,s,steps,bits,ok ⟨r,n,A⟩⟩

theorem budget :
    open Finset Matrix Module Function in
    open Subdivision PathTest in
    open scoped Classical in
    (∀ b, ShiftAt (RecoverGraph.z b) (2 * RecoverGraph.groups b)) →
      RecoverGraph.Recovery := fun solve ↦ Envelope.afterExtension fun b ↦ reduction _ _ (solve b)

end GroupOptimization.DeltaModularIP.Shared.PathShift
