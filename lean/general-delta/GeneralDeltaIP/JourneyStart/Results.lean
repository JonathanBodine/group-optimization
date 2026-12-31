import GeneralDeltaChallenges.JourneyFamily
import GeneralDeltaIP.WallGraphSector.Results
import GroupOptimization.Digraph.Menger

/-! # From disjoint connected sets to a linkage with all prescribed starts -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open DirectedPaths Finset WallGraph
open scoped Classical

theorem toLinkage : ToLinkage := by
  rintro E V _ d a b p Y ⟨T,dis,paths⟩
  rcases linkage_or_barrier (graph a b) (Set.range p).toFinset Y.toFinset d with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,small⟩
  · have size : (Set.range p).toFinset.card ≤ d := by
      have eq : (Set.range p).toFinset = univ.image p := by
        ext x
        simp
      rw [eq]
      exact card_image_le.trans (by simp)
    have all := eq_of_subset_of_card_le start (size.trans L.card_starts.ge)
    refine ⟨L,by rw [all,Set.coe_toFinset],?_⟩
    exact fun _ hx ↦ Set.mem_toFinset.mp (stop hx)
  have hit (i : Fin d) : ∃ x ∈ C \ P, x ∈ T i := by
    obtain ⟨conn,first,y,hy,last⟩ := paths i
    by_contra miss
    have push {x} (hx : x ∈ T i) (mem : x ∈ C) : x ∈ P :=
      by_contra fun off ↦ miss ⟨x,mem_sdiff.mpr ⟨mem,off⟩,hx⟩
    have cover := Tied.closed conn (P : Set V) first
      (push first (start (Set.mem_toFinset.mpr (Set.mem_range_self i))))
      (fun u _ hu v hv edge ↦ push hv (step u hu v edge))
    exact disjoint_left.mp stop (cover last) (Set.mem_toFinset.mpr hy)
  choose x hx used using hit
  have inj : Function.Injective (fun i ↦ (⟨x i,hx i⟩ : ↥(C \ P))) := by
    intro i j eq
    have same : x i = x j := congrArg Subtype.val eq
    exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (used i) (same.symm ▸ used j)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact (small.not_ge le).elim

end GroupOptimization.GeneralDeltaIP.Journey
