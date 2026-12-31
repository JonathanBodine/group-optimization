import GeneralDeltaIP.MarkedSegments.Safe

/-! # Disjoint marked segments in the original direction

Use every marked state on each selected interval. Since the entire
trail has distinct physical sites, the union of the intervals lies
on one sheet and the mark count is preserved on passing to sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset MarkedSegments
open scoped Classical

theorem markedSegments : MarkedSegments := by
  intro I V f R A b n d t pos small size robust M walk sub
  obtain ⟨L, ok, dis⟩ := intervals t pos walk
    (size.trans (robust.1.symm.trans_le (length_marks sub)))
  have insideM (x) (hx : x ∈ forward L) : x ∈ M := by
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp hx
    exact (ok i).2.2 x (List.mem_toFinset.mp mem)
  let S (i) := (marks A (L i)).toFinset
  refine ⟨L, S, ⟨⟨?_, dis⟩, safe robust small (fun i ↦ ⟨(ok i).1, (ok i).2.1⟩) dis,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨block, trail, _⟩ := ok i
    exact ⟨block.ne, trail.1.imp_of_mem_imp fun x y hx hy edge ↦
      ⟨trail.2.2 x hx, trail.2.2 y hy, edge⟩, trail.2.1⟩
  · intro x hx hm
    exact mate_distinct x (List.inj_on_of_nodup_map walk.2.1 (insideM _ hm) (insideM _ hx) rfl)
  · exact fun _ _ hx ↦ List.mem_toFinset.mpr (mem_marks.mp (List.mem_toFinset.mp hx)).1
  · intro i v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_marks.mp (List.mem_toFinset.mp hx)).2
  intro i
  have nd : (L i).Nodup := List.Nodup.of_map _ (ok i).2.1.2.1
  have simple : (marks A (L i)).Nodup := nd.filter _
  exact (ok i).1.many.trans_eq (List.toFinset_card_of_nodup simple).symm

end GroupOptimization.GeneralDeltaIP.Flow
