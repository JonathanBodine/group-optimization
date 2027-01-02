import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.UnbalancedCyclesFromReturnsHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

omit [Fintype V] [Fintype E] in
private lemma unbalancedCyclesFromReturns_aux_between (R : Path (cover H))
    {x y : State V} (hx : x ∈ R.states) (hy : y ∈ R.states) :
    ∃ Q : Path (cover H), Q.states ⊆ R.states ∧ x ∈ Q.states ∧ y ∈ Q.states ∧
      (Q.first = x ∧ Q.last = y ∨ Q.first = y ∧ Q.last = x) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have part (i j) (ij : i ≤ j) := anchoredFenceFromMarkedPathExplicit_aux_slice R i j ij
    (cover H) rfl (fun l _ _ ↦ R.inside.2 l)
  rcases le_total a b with h|h
  · obtain ⟨Q,u,v,s⟩ := part a b h
    exact ⟨Q,s,⟨0,u⟩,⟨Fin.last _,v⟩,.inl ⟨u,v⟩⟩
  · obtain ⟨Q,u,v,s⟩ := part b a h
    exact ⟨Q,s,⟨Fin.last _,v⟩,⟨0,u⟩,.inr ⟨u,v⟩⟩

omit [Fintype V] [Fintype E] in
private lemma unbalancedCyclesFromReturns_aux_exterior (R T : Path (cover H))
    (free : MateFree R.states) (ret : Representative T R.states)
    (ends : R.vertices ∩ T.vertices = {T.first.1, T.last.1}) (i : Fin T.length) :
    mate (T.vertex i.castSucc) ∉ R.states ∧ T.vertex i.succ ∉ R.states := by
  have hlast : mate T.last ∈ R.states := by
    obtain ⟨y,hy,e⟩ := ret.2.2
    rwa [← e,signsAlongTheDoubleCover_aux_mate]
  have atEnd (j) (h : (T.vertex j).1 ∈ R.vertices) : j = 0 ∨ j = Fin.last T.length := by
    have ht : (T.vertex j).1 ∈ R.vertices ∩ T.vertices :=
      ⟨h,_,Set.mem_range_self j,rfl⟩
    rw [ends,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    exact ht.imp (fun e ↦ T.simple (ret.1 (Set.mem_range_self j) (Set.mem_range_self 0) e))
      (fun e ↦ T.simple (ret.1 (Set.mem_range_self j) (Set.mem_range_self (Fin.last _)) e))
  constructor
  · intro h
    have e := (atEnd i.castSucc ⟨_,h,rfl⟩).resolve_right (by simp)
    rw [e] at h
    exact signsAlongTheDoubleCover_aux_distinct T.first (free ret.2.1 h rfl)
  · intro h
    have e := (atEnd i.succ ⟨_,h,rfl⟩).resolve_left (by simp)
    rw [e] at h
    exact signsAlongTheDoubleCover_aux_distinct T.last (free h hlast rfl)

/- Close the return along the intervening segment, read in either direction.
The walk in the undirected lift joins a state to its mate. Its projection
has sign −1, so the negative closed walk clause of K.1 applies. -/
private lemma unbalancedCyclesFromReturns_aux_one (hH : Loopless H)
    (R T : Path (cover H)) (free : MateFree R.states) (ret : Representative T R.states)
    (ends : R.vertices ∩ T.vertices = {T.first.1, T.last.1}) :
    ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ R.vertices ∪ T.vertices := by
  obtain ⟨y,hy,ey⟩ := ret.2.2
  obtain ⟨Q,sub,first,last,_⟩ := unbalancedCyclesFromReturns_aux_between R ret.2.1 hy
  let L := anchoredFenceFromMarkedPathExplicit_aux_list Q
  let M := anchoredFenceFromMarkedPathExplicit_aux_list T
  let f := rounding_aux_dart hH
  have hQ := anchoredFenceFromMarkedPathExplicit_aux_trail hH Q (free.mono sub)
  have hT := anchoredFenceFromMarkedPathExplicit_aux_trail hH T ret.1
  have route : Flow.RegularPath (Flow.exterior (Flow.inside f Finset.univ) L.toFinset)
      L.toFinset M := by
    refine ⟨List.isChain_ofFn.mpr ?_,hT.2.1,by simp [M,anchoredFenceFromMarkedPathExplicit_aux_list],
      ?_,?_⟩
    · intro j hj
      let i : Fin T.length := ⟨j,by omega⟩
      obtain ⟨a,b⟩ := unbalancedCyclesFromReturns_aux_exterior R T free ret ends i
      refine ⟨⟨Finset.mem_univ _,Finset.mem_univ _,T.edge i,
        (rounding_aux_goes hH _ _ _).mpr ?_⟩,?_,?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact T.inside.2 i
      · rw [← rounding_aux_mate,List.mem_toFinset]
        exact fun h ↦ a (sub ((anchoredFenceFromMarkedPathExplicit_aux_mem Q _).mp h))
      · rw [List.mem_toFinset]
        exact fun h ↦ b (sub ((anchoredFenceFromMarkedPathExplicit_aux_mem Q _).mp h))
    · have hf (ne : M ≠ []) : M.head ne = rounding_aux_code T.first := List.head_ofFn ne
      rw [hf,List.mem_toFinset]
      exact (anchoredFenceFromMarkedPathExplicit_aux_mem Q _).mpr first
    · have hl (ne : M ≠ []) : M.getLast ne = rounding_aux_code T.last := List.getLast_ofFn ne
      rw [hl,← rounding_aux_mate,← ey,signsAlongTheDoubleCover_aux_mate,List.mem_toFinset]
      exact (anchoredFenceFromMarkedPathExplicit_aux_mem Q _).mpr last
  have neg : Flow.Negative f (Flow.used L ∪ Flow.used M) :=
    Flow.PlainReturn.negative (by simp [L,anchoredFenceFromMarkedPathExplicit_aux_list])
      (hQ.1.imp fun _ _ h ↦ ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩) (Finset.Subset.refl _) route
  obtain ⟨C,hc,hs⟩ := rounding_aux_unbalanced hH (mateOrbits_aux_pack H)
    (Flow.both (Flow.used L ∪ Flow.used M)) neg
  refine ⟨C,hc,fun v hv ↦ ?_⟩
  have mem := (Flow.sites_sub.mpr (Finset.Subset.refl (Flow.both (Flow.used L ∪ Flow.used M))))
    (hs hv)
  rcases Finset.mem_union.mp mem with h|h
  · exact .inl ((Set.image_mono sub) ((anchoredFenceFromMarkedPathExplicit_aux_used Q).mp h))
  · exact .inr ((anchoredFenceFromMarkedPathExplicit_aux_used T).mp h)

/-- Unbalanced cycles in the proof of Lemma K.7. Each mate-free return runs from a departure
on its segment to the mate of a departure and meets the segment over H only at its ends.
The return and the intervening subpath project to a closed walk of sign −1. Lemma K.1
gives an unbalanced cycle in H for each pair, vertex-disjoint across pairs. -/
theorem unbalancedCyclesFromReturns (hH : Loopless H) (R T : Fin k → Path (cover H))
    (hfree : ∀ j, MateFree (R j).states) (hret : ∀ j, Representative (T j) (R j).states)
    (hdis : Pairwise fun i j ↦ Disjoint ((R i).vertices ∪ (T i).vertices)
      ((R j).vertices ∪ (T j).vertices))
    (hends : ∀ j, (R j).vertices ∩ (T j).vertices = {(T j).first.1, (T j).last.1}) :
    ∃ C : Fin k → H.Cycle, (Pairwise fun i j ↦ Disjoint (Set.range (C i).vertex)
      (Set.range (C j).vertex)) ∧ ∀ j, (C j).Unbalanced ∧
        Set.range (C j).vertex ⊆ (R j).vertices ∪ (T j).vertices := by
  choose C neg inside using fun i ↦
    unbalancedCyclesFromReturns_aux_one hH (R i) (T i) (hfree i) (hret i) (hends i)
  exact ⟨C,fun i j ne ↦ (hdis ne).mono (inside i) (inside j),fun i ↦ ⟨neg i,inside i⟩⟩

end
end GroupOptimization.DeltaModularIP.Words
end
