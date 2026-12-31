import GeneralDeltaChallenges.FlowEquality
import GeneralDeltaIP.CriticalLift.Sites
import GroupOptimization.Corollaries.ErdosPosa

/-! # Passing from cycle confinement to closed walks under deletions -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open GainGraphs PackingTransversals WallAccess Finset
open scoped Classical

theorem trappedWalk {V E G : Type} [Fintype E] [AddCommGroup G]
    {D : GainMultidigraph V E G} {U : Finset V} {H : AddSubgroup G}
    (h : Trapped D U H) (W : Walk D) (cl : W.finish = W.start)
    (sub : ∀ x ∈ W.verts, x ∈ U) : W.gain ∈ H := by
  let R := onArcs D (inside D U)
  have hR : Trapped R U H := by
    rw [trapped_iff, restrict_spectrum, inter_self]
    exact trapped_iff.mp h
  have all (C : SimpleCycle R) : C.gain ∈ H := by
    apply hR
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (mem_filter.mp e.property).2.1
  have useEdge (e) (he : e ∈ W.arcs) : e ∈ inside D U :=
    mem_filter.mpr ⟨mem_univ _,sub _ (tail_mem_verts _ he),sub _ (head_mem_verts _ he)⟩
  obtain ⟨P,hs,ht,he,_⟩ := restrictWalk (inside D U) W useEdge
  have closed : Follows R P.start P.arcs P.start := by
    have hf := P.follows
    rw [ht, cl, ← hs] at hf
    exact hf
  have gain := closed_gain_mem H all _ closed
  unfold Walk.gain
  rw [← he,List.map_map]
  exact gain

theorem walkOfCycles : FlowEquality → FlowWalkEquality := by
  intro solve p h
  obtain ⟨d,bound⟩ := solve p h
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ size pack missing
  obtain ⟨X,H,small,proper,cut⟩ := bound f γ size pack missing
  refine ⟨X,H,small,proper,fun W cl free ↦ ?_⟩
  apply trappedWalk (U := univ \ both X) _ W cl
  · exact fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _,free x hx⟩
  exact fun C sub ↦ cut C (disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp (sub h)).2)

end GroupOptimization.GeneralDeltaIP.Flow
