import GeneralDeltaIP.ReachCode.Visit
import GroupOptimization.Graphic.GridProgram

/-! # The reachability loop of ReachCode.VisitCode with source in Type*.
The larger source universe allows the labelling's group to vary with the input. -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Finset GroupSFM.Machine Stable Stable.Numbering
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {W : Ω → Type} [∀ i, Fintype (W i)]
    {L : ∀ i, Stable.Numbering (W i)} {D : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}

private theorem expandCode {R : ∀ i, Finset (W i)}
    (data : SP E (fun i ↦ (L i).edges (D i))) (seen : SP E (fun i ↦ (L i).bits (R i))) :
    SP E (fun i ↦ (L i).bits (univ.filter fun v ↦ v ∈ R i ∨ ∃ u ∈ R i, (u,v) ∈ D i)) := by
  unfold bits table at seen ⊢
  unfold edges table at data
  refine seen.len.vec fun _ l hv ↦ ?_
  have old := (seen.pull l).get (i := fun i ↦ i.2) hv
  have step := (seen.len.pull l).any
    (R := fun i j ↦ (L i.1).e j ∈ R i.1 ∧ ((L i.1).e j,(L i.1).e i.2) ∈ D i.1) ?_
  · refine (old.disj step).iff fun i ↦ ?_
    rw [mem_filter, and_iff_right (mem_univ _)]
    apply or_congr_right
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, hj⟩
    · rintro ⟨u, hu⟩
      obtain ⟨j, rfl⟩ := (L i.1).e.surjective u
      exact ⟨j, hu⟩
  · intro F r hu
    have prev := (seen.pull (r.trans l)).get (i := fun i ↦ i.2) hu
    have row := (data.pull (r.trans l)).get (i := fun i ↦ i.2) hu
    exact prev.conj (row.get (i := fun i ↦ i.1.2) (hv.pull r))

theorem visitCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) :
    SP E (fun i ↦ (L i).bits (visit (D i) (s i) (L i).n)) := by
  let state := fun i k ↦ (L i).bits (visit (D i) (s i) k)
  have size : SP E (fun i ↦ .idx (L i).n) := edges.len
  have init : SP E (fun i ↦ state i 0) := by
    unfold state bits table
    refine size.vec fun _ l hi ↦ ?_
    unfold key at first
    refine (hi.eqFin (first.pull l)).iff fun i ↦ ?_
    simp [visit, Equiv.eq_symm_apply]
  have store : Storage E (fun i ↦ (L i).n) state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state, bits, table, Value.words, Value.width]
    · have n := size.idx_time
      exact (((n.add n).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold init store fun F l _ seen ↦ ?_
  exact expandCode (E := F) (L := fun i ↦ L i.1) (D := fun i ↦ D i.1)
    (R := fun i ↦ visit (D i.1) (s i.1) i.2.val) (edges.pull l) seen

theorem canReachCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ .bit (decide (CanReach (D i) (s i) (t i)))) := by
  have seen := visitCode edges first
  unfold bits table at seen
  refine (seen.get (i := fun i ↦ (L i).e.symm (t i)) last).iff fun i ↦ ?_
  rw [Equiv.apply_symm_apply, visitAll]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice
