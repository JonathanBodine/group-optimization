import GeneralDeltaIP.AstraStars.Choice
import GeneralDeltaIP.Paper4.Run
import GeneralDeltaIP.DisplaySingle.Results

/-! # Lemma 10.5. All centers with exact exception and kernel descriptions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open Paper.S4 Paper.S4.Center Classify

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m k a : Ω → ℕ}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)}
    {F : ∀ i, Family (A i) (u i)} {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}

variable {S : ∀ i, SignedTree (n i) (m i) (k i)}
    {home : ∀ i, Fin (n i) → Fin (m i)}

private theorem encodeTree (own : ∀ i, Packing.Owns (S i) (home i))
    (dim : SP E (fun i ↦ .idx (n i))) (tree : SP E (fun i ↦ (S i).encode)) :
    SP E (fun i ↦ (layout (S i) (home i)).encode) := by
  refine tree.snd.len.both <| tree.fst.snd.len.vec fun _ l j ↦ ?_
  have edge := (tree.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have side := DisplayTree.branchCode (Ω := Steps k) (S := fun i ↦ S i.1)
    (home := fun i ↦ home i.1) (j := fun i ↦ i.2)
    (fun i ↦ own i.1) (dim.pull l) (tree.pull l) j
  exact edge.fst.both (edge.snd.both side)

private theorem nativeCode (own : ∀ i, Packing.Owns (S i) (home i))
    (dim : SP E (fun i ↦ .idx (n i))) (tree : SP E (fun i ↦ (S i).encode))
    (idx : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .mask (native (layout (S i) (home i)) (u i))) := by
  have bag := tree.snd.get (i := u) idx
  refine dim.mask fun _ l j ↦ ?_
  have hit := ((bag.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j).fst
  refine hit.congr fun i ↦ congrArg Value.bit ?_
  have mem : i.2 ∈ native (layout (S i.1) (home i.1)) (u i.1) ↔
      ((S i.1).pos (u i.1) i.2).isSome := by
    rw [own i.1]
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  simp [mem]

private theorem allNodes {r : Ω → ℕ} {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (model : ∀ i, Model (T i) (S i))
    (proof : ∀ i, preciseTree (S i) ∧ singletonLive (S i)) (own : ∀ i, Packing.Owns (S i) (home i))
    (span : ∀ i, space (B i) = Binary.rowSpace (T i))
    (mat : Binary src (fun i ↦ SignTable.source (B i)))
    (tree : Binary src (fun i ↦ (S i).encode)) :
    ∃ out : ∀ i, Fin (m i) → Value, Binary src (fun i ↦
      .pair (layout (S i) (home i)).encode (.vec (m i) (out i))) ∧
      ∀ i u, result (layout (S i) (home i)) u (Binary.rowSpace (T i)) (out i u) := by
  let A := fun i ↦ layout (S i) (home i)
  have enc : Binary src (fun i ↦ (A i).encode) :=
    Binary.map mat.fst (mat.snd.fst.pair tree) fun _ h ↦ encodeTree own h.fst h.snd
  have branch : Procedure (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ result (A i.1) i.2 (Binary.rowSpace (T i.1))) := by
    let d := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
    have view := d.fst.seq (enc.pull Sigma.fst)
    have bin := d.fst.seq (mat.pull Sigma.fst)
    have whole := d.fst.seq (tree.pull Sigma.fst)
    have mask : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
        (fun i ↦ .mask (native (A i.1) i.2)) := by
      refine Binary.map bin.fst (bin.snd.fst.pair (whole.pair d.snd)) fun _ h ↦ ?_
      exact nativeCode (Ω := Steps m) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1)
        (u := fun i ↦ i.2) (fun i ↦ own i.1) h.fst h.snd.fst h.snd.snd
    exact atNode (Ω := Steps m) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1)
      (T := fun i ↦ T i.1) (B := fun i ↦ B i.1) (u := fun i ↦ i.2)
      (fun i ↦ model i.1) (fun i ↦ proof i.1) (fun i ↦ own i.1) (fun i ↦ span i.1) bin view d.snd mask
  obtain ⟨out,h,ok⟩ := Procedure.tab (p := fun i u ↦ result (A i) u (Binary.rowSpace (T i)))
    enc.fst branch
  exact ⟨out,enc.pair h,ok⟩

theorem construction : Construction := by
  have arg : Binary Input.source Input.source := Act.arg _ rfl
  obtain ⟨q,d,e,C,run⟩ := Classify.build
  have dim := (indexBound (Act.len arg.snd.snd)).add (indexBound arg.snd.fst)
  obtain ⟨_,code,ok⟩ := subroutine arg dim fun i ↦ run _ _ i.T i.pos i.tu
  choose m k S count _ proof model eq using ok
  have tree : Binary Input.source (fun i ↦ (S i).encode) := actCongr code eq
  choose home own using fun i ↦ Packing.exists_home (model i).1
  obtain ⟨_,B,bin,span⟩ := Pruning.comparator (T := Input.T)
    arg.fst arg.snd.fst arg.snd.snd Input.tu
  obtain ⟨out,program,views⟩ := allNodes (T := Input.T) (S := S) (home := home) (B := B)
    model proof own span bin tree
  exact ⟨C,bitRun_iff.mpr (program.result fun i ↦ ⟨_,_,layout (S i) (home i),out i,
    count i,DisplayTree.width (model i) (own i),views i,rfl⟩)⟩

/-- The pre-existing center procedures can be used directly. -/
theorem toAnswer {n m k : ℕ} {A : Tree n m k} {u : Fin m} {W : DisplayTree.Space n} {y : Value}
    (h : result A u W y) : Center.answer A u W y := by
  obtain ⟨D,p,V,view,_,res⟩ := h
  refine ⟨D,p,V,view,?_⟩
  rcases res with ⟨primal,cert,out⟩|graph
  · exact .inl ⟨primal,cert.1.le,out⟩
  exact .inr graph

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
