import GeneralDeltaIP.Paper4.CenterRows
import GeneralDeltaIP.Paper4.Wing

/-! # Computing the tables for all the wings of a specified center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m k a : Ω → ℕ}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)}
    {F : ∀ i, Family (A i) (u i)} {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}

private theorem tablesCode {X : ∀ i, Finset (Fin (n i))}
    (mat : Binary src (fun i ↦ SignTable.source (B i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    Procedure src (fun i y ↦ ∃ f : Tables (X i).card, y = f.raw ∧
      space f.Q = DisplayTree.segment (space (B i)) (X i) true ∧
      space f.P = DisplayTree.segment (space (B i)) (X i) false) := by
  apply Procedure.iff_binary.mpr
  refine Gain.Reading.Core.chooseAct (P := fun i y ↦ ∃ f : Tables (X i).card, y = f.raw ∧
      space f.Q = DisplayTree.segment (space (B i)) (X i) true ∧
      space f.P = DisplayTree.segment (space (B i)) (X i) false)
    mat.fst (mat.pair mask) fun _ h ↦ ?_
  obtain ⟨Q,q,he⟩ := DisplayTree.binarySegment true (A := B) (X := X) h.fst h.snd
  obtain ⟨P,p,hp⟩ := DisplayTree.binarySegment false (A := B) (X := X) h.fst h.snd
  exact ⟨_,h.snd.card.both (q.snd.snd.both p.snd.snd),
    fun i ↦ ⟨⟨Q i,P i⟩,rfl,he i,hp i⟩⟩

private theorem meetCode {j : ∀ i, Fin (k i)}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (tree : Binary src (fun i ↦ (A i).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val)) (edge : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ .bit (decide ((A i).meets (u i) (j i)))) := by
  refine Binary.map seed (tree.pair (idx.pair edge)) fun _ t ↦ ?_
  have entry := t.fst.snd.get (i := j) t.snd.snd
  exact ((entry.fst.eq t.snd.fst).disj (entry.snd.fst.eq t.snd.fst)).iff fun _ ↦
    by simp [Tree.meets,Fin.ext_iff]

theorem tables (mat : Binary src (fun i ↦ SignTable.source (B i)))
    (tree : Binary src (fun i ↦ (A i).encode)) (idx : Binary src (fun i ↦ .idx (u i).val))
    (promise : ∀ i j, (A i).meets (u i) j →
      Shore.marked (space (B i)) ((A i).away (u i) j)) :
    ∃ F : ∀ i, Family (A i) (u i), Binary src (fun i ↦ facts (A i) (u i) (F i)) ∧
      ∀ i, sound (A i) (u i) (F i) (space (B i)) := by
  let X := fun i j ↦ (A i).away (u i) j
  let test := fun i j (y : Value) ↦ ∃ f : Tables (X i j).card,
    y = .pair (.bit (decide ((A i).meets (u i) j))) (.pair (.mask (X i j)) f.raw) ∧
    space f.Q = DisplayTree.segment (space (B i)) (X i j) true ∧
    space f.P = DisplayTree.segment (space (B i)) (X i j) false
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map mat.fst tree fun _ t ↦ t.snd.len
  have branch : Procedure (fun i : Steps k ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ test i.1 i.2) := by
    let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
    have enc := d.fst.seq (tree.pull Sigma.fst)
    have ctr := d.fst.seq (idx.pull Sigma.fst)
    have bin := d.fst.seq (mat.pull Sigma.fst)
    have mask := Pruning.awayCode (Ω := Steps k) (A := fun i ↦ A i.1)
      (u := fun i ↦ u i.1) (j := fun i ↦ i.2) bin.fst enc ctr d.snd
    have inc := meetCode (Ω := Steps k) (A := fun i ↦ A i.1)
      (u := fun i ↦ u i.1) (j := fun i ↦ i.2) bin.fst enc ctr d.snd
    obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp (tablesCode (Ω := Steps k)
      (B := fun i ↦ B i.1) (X := fun i ↦ X i.1 i.2) bin mask)
    refine (inc.pair (mask.pair code)).result fun i ↦ ?_
    obtain ⟨f,out,eq,ep⟩ := ok i
    exact ⟨f,by rw [out],eq,ep⟩
  obtain ⟨_,program,good⟩ := Procedure.tab (p := test) count branch
  choose F eq left right using good
  refine ⟨F,program.congr (fun i ↦ congrArg (Value.vec _) (funext (eq i))),fun i j inc ↦ ?_⟩
  refine ⟨?_,left i j,right i j⟩
  unfold Tables.Certified
  rw [left,right]
  exact promise i j inc

def blocks {n m k} (A : Tree n m k) (u : Fin m) (F : Family A u) :=
  Value.vec k fun j ↦ .pair (.mask (A.away u j)) (F j).wing.encode

theorem blocksCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ facts (A i) (u i) (F i))) :
    Binary src (fun i ↦ blocks (A i) (u i) (F i)) := by
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map seed data fun _ t ↦ t.len
  unfold blocks
  refine Binary.tab count ?_
  let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have unit := d.fst.seq (seed.pull Sigma.fst)
  have raw := d.fst.seq (data.pull Sigma.fst)
  have entry : Binary (fun i : Steps k ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .pair (.mask ((A i.1).away (u i.1) i.2)) (F i.1 i.2).raw) :=
    Binary.map unit (raw.pair d.snd) fun _ h ↦ (h.fst.get (i := fun i ↦ i.2) h.snd).snd
  exact entry.fst.pair (Tables.wingCode (Ω := Steps k) (F := fun i ↦ F i.1 i.2) unit entry.snd)

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
