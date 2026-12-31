import GeneralDeltaIP.SmallSets.Basic
import GroupOptimization.Graphic.GridProgram

/-! # Machine programs for subsets of vertices and ordered pairs

For one tuple index, recursively extract the last slot and compare
it with each vertex number. The absent slot never matches a vertex.
Pair sets use the same routine followed by reshaping into a table.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {W : Ω → Type} {L : ∀ i, Numbering (W i)}

theorem smallCount (K : ℕ) {n : Ω → ℕ} (size : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx ((n i+1)^K)) := by
  induction K with
  | zero => exact Run.one E
  | succ K ih => exact ih.mul (size.add (Run.one E))

theorem smallCode (K : ℕ) {a : ∀ i, Fin (((L i).n+1)^K)}
    (size : SP E (fun i ↦ .idx (L i).n)) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ (L i).bits (smallSet (L i) K (a i))) := by
  unfold Numbering.bits Numbering.table
  induction K with
  | zero =>
    refine size.vec fun D _ _ ↦ (Run.no D).congr fun i ↦ ?_
    simp [smallSet]
  | succ K ih =>
    have count := smallCount K size
    have width := size.add (Run.one E)
    have tail := ih (a := fun i ↦ Graphic.Grid.row (a i)) (count.gridRow width idx)
    have head := width.unpackVertex count idx
    refine size.vec fun _ l key ↦ ?_
    have old := (tail.pull l).get (i := fun i ↦ i.2) key
    refine (old.disj (key.eq (head.pull l))).iff fun i ↦ ?_
    rw [smallSet_succ,mem_union,mem_slot]
    rfl

private theorem prod_pack {T : Type} (M : Numbering T) (u v : Fin M.n) :
    (M.prod M).e (Graphic.Grid.pack u v) = (M.e u,M.e v) :=
  congrArg (Equiv.prodCongr M.e M.e) (finProdFinEquiv.symm_apply_apply (u,v))

theorem smallEdges (K : ℕ) {a : ∀ i, Fin ((((L i).prod (L i)).n+1)^K)}
    (size : SP E (fun i ↦ .idx (L i).n)) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ (L i).edges (smallSet ((L i).prod (L i)) K (a i))) := by
  have bits := smallCode K (L := fun i ↦ (L i).prod (L i)) (a := a) (size.mul size) idx
  unfold Numbering.bits Numbering.table at bits
  unfold Numbering.edges Numbering.table
  refine size.vec fun _ l u ↦ (size.pull l).vec fun _ r v ↦ ?_
  have key := (size.pull (r.trans l)).packIndex (u.pull r) v
  refine ((bits.pull (r.trans l)).get
    (i := fun i ↦ Graphic.Grid.pack i.1.2 i.2) key).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  rw [prod_pack]

end GroupOptimization.GeneralDeltaIP.Stable
