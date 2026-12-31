import GeneralDeltaChallenges.BlocksBands
import GeneralDeltaIP.WallGraphSector.Results

/-! # The concentric guards separate the two terminal sets -/

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Rooms WallGraph

theorem chain_of : Bands → Chain := by
  rintro bands E V G o L P r w ground k l Y pos large sub conn ⟨z,hz,za⟩ inside
  have info := bands ground large
  have off (i) (hi : 0 < i) (il : i ≤ l) : Disjoint Y (guard P r k i) := by
    obtain ⟨_,areaSub,_,_,_,incl,_⟩ := info i hi il
    exact Set.disjoint_left.mpr fun _ hy hg ↦ hg.2 (incl (inside ⟨hy,areaSub hg⟩))
  refine ⟨?_,sub,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,seeds,_⟩ := info 1 (by omega) pos
    intro v hv
    rcases seeds (Or.inl hv) with h | h
    · exact ground.low h
    exact ground.inside h.1
  · intro i hi il
    obtain ⟨_,areaSub,live,tied,_⟩ := info i hi il
    exact ⟨areaSub.trans ground.inside,live,tied⟩
  · intro i hi il
    obtain ⟨_,areaSub,_,_,seeds,_⟩ := info i hi il
    apply Set.disjoint_left.mpr
    intro v hv hg
    rcases seeds hv with h | h
    · exact Set.disjoint_left.mp ground.off h (areaSub hg)
    exact h.2 hg.1
  · intro i hi il
    obtain ⟨_,_,_,_,_,_,later⟩ := info i hi il
    apply Set.disjoint_left.mpr
    rintro v (hy|⟨j,ij,jl,hj⟩) hg
    · exact Set.disjoint_left.mp (off i hi il) hy hg
    exact hg.2 (later j ij jl hj)
  rintro i hi il S su tied miss ⟨x,hx,hs⟩
  obtain ⟨fits,_,_,_,seeds,incl,later⟩ := info i hi il
  apply Set.disjoint_left.mpr
  rintro v hv (hy|⟨j,ij,jl,hj⟩)
  · have dis := ground.stop fits (S ∪ Y) (Set.union_subset su sub)
      (tied.merge conn ⟨v,hv,hy⟩) (Set.disjoint_union_left.mpr ⟨miss,off i hi il⟩)
      ⟨x,Or.inl hx,seeds hs⟩
    exact Set.disjoint_left.mp dis (Or.inr hz) (incl (inside ⟨hz,za⟩))
  exact Set.disjoint_left.mp (ground.stop fits S su tied miss ⟨x,hx,seeds hs⟩)
    hv (later j ij jl hj)

end GroupOptimization.GeneralDeltaIP.Blocks
