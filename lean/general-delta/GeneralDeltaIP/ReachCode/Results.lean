import GeneralDeltaIP.ReachCode.Prune
import GeneralDeltaIP.ReachCode.VisitCode

/-! # Testing each edge deletion by the reachability program -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Numbering

open Finset GroupSFM.Machine
open scoped Classical

private theorem prod_e {T : Type} (M : Numbering T) (j : Fin (M.n * M.n)) :
    (M.prod M).e j =
      (M.e (Graphic.Grid.row j), M.e (finProdFinEquiv.symm j).2) := rfl

variable {Ω : Type} {E : Env Ω} {W : Ω → Type} [∀ i, Fintype (W i)]
    {L : ∀ i, Numbering (W i)} {D : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}

omit [∀ i, Fintype (W i)] in
private theorem eraseCode {j : ∀ i, Fin ((L i).n * (L i).n)}
    (data : SP E (fun i ↦ (L i).edges (D i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (L i).edges ((D i).erase (((L i).prod (L i)).e (j i)))) := by
  unfold edges table at data ⊢
  have row := data.len.gridRow data.len idx
  have col := data.len.unpackVertex data.len idx
  refine data.len.vec fun _ l hu ↦ (data.len.pull l).vec fun _ r hv ↦ ?_
  have same := ((hu.pull r).eqFin (row.pull (r.trans l))).conj (hv.eqFin (col.pull (r.trans l)))
  have line := (data.pull (r.trans l)).get (i := fun i ↦ i.1.2) (hu.pull r)
  have edge := line.get (i := fun i ↦ i.2) hv
  refine (same.neg.conj edge).iff fun i ↦ ?_
  rw [mem_erase, prod_e]
  simp

theorem routeCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ (L i).edges (route (L i) (D i) (s i) (t i))) := by
  let state := fun i k ↦ (L i).edges (prune (L i) (D i) (s i) (t i) k)
  let count := fun i ↦ (L i).n * (L i).n
  have size : SP E (fun i ↦ .idx (count i)) := edges.len.mul edges.len
  have store : Storage E count state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state, Numbering.edges, table, Value.words, Value.width]
    · have n := edges.len.idx_time
      exact ((((n.mul ((n.add n).add (.const 1))).add n).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦
        Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold edges store fun F l idx current ↦ ?_
  let old := fun i : Steps count ↦ prune (L i.1) (D i.1) (s i.1) (t i.1) i.2.val
  have cut := eraseCode (E := F) (L := fun i ↦ L i.1) (D := old) (j := fun i ↦ i.2)
    current idx
  have test := canReachCode cut (first.pull l) (last.pull l)
  refine (test.ite cut current).congr fun i ↦ ?_
  have valid : i.2.val < ((L i.1).prod (L i.1)).n := i.2.isLt
  simp only [state, prune, dite_eq_left valid, old]
  split
  · next h => exact congrArg (L i.1).edges (ite_eq_left h).symm
  · next h => exact congrArg (L i.1).edges (ite_eq_right h).symm

end GroupOptimization.GeneralDeltaIP.Stable.Numbering
