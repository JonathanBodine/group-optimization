import GeneralDeltaChallenges.WallRegionAttach
import GeneralDeltaIP.WallRegionOpposite.Results
import GeneralDeltaIP.WallRegionAdmissible.Results
import GeneralDeltaIP.WallRegionDrawn.Results
import GeneralDeltaIP.WallRegionWords.Results

/-! # A physical factor linked to the streets follows their side of a mask -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Tracks
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {W : Window P} {S : Set P.Labels}

private theorem masked_entry {x y : Bits (P.F ⊕ Tracks.Mark P.D)}
    (mask : ∀ e ∈ P.withinSet W.tiles, P.output y e = S.indicator (P.output x) e)
    {j : P.F} (seen : W.sees (P.q j)) :
    y (.inl j) = (P.physical S).indicator (phys P.F (Tracks.Mark P.D) x) j := by
  have mem : Sum.inl j ∈ P.labels := .inl ⟨j,seen.1,rfl⟩
  let e : P.Labels := ⟨.inl j,mem⟩
  have inside : e ∈ P.withinSet W.tiles := by
    change P.loc e ⊆ W.tiles
    rw [physicalSites a m t P e j rfl]
    rintro _ ⟨v,ne,rfl,hit⟩
    obtain ⟨w,rfl⟩ := seen.2 v ne hit
    exact ⟨_,(W.placed.owner_node P.D w).symm⟩
  have iff : j ∈ P.physical S ↔ e ∈ S := by
    constructor
    · rintro ⟨d,hd,eq⟩
      exact (show d = e from Subtype.ext eq) ▸ hd
    exact fun h ↦ ⟨e,h,rfl⟩
  refine (mask e inside).trans ?_
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (iff.mpr he)]
    rfl
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (mt iff.mp he)]

theorem attach_of_equalized (eq : Equalized) : Attach := by
  intro a m t P W S mask out i hi link
  obtain ⟨seen,v,ne,hit,other⟩ := link
  obtain ⟨x,hx,zero,opp⟩ := opposite P.T P.q (P.physical S) i v (.inl P.o)
    P.faithful P.even P.parts P.connected hi ne hit
  obtain ⟨z,hz,masked⟩ := mask (P.output x) ((grounded a m t P).2.le ⟨_,hx,rfl⟩)
  rw [← (grounded a m t P).1] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨b,constant⟩ := eq a m t P W y fun e he ↦
    (masked e ((drawn a m t P W).2.2.2.1 he)).trans (Set.indicator_of_notMem (out he) _)
  refine opp y hy.1 b (fun j hj ↦ masked_entry masked (hj.symm ▸ seen))
    (fun w nw hw ↦ constant w (seen.2 w nw hw)) ?_
  intro root
  obtain ⟨g,hg,ground,miss⟩ := other root
  have atRoot : y (.inr (.inl P.o)) = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨_,rfl⟩
  rw [atRoot]
  refine force P.even ground hy.1 atRoot ?_ (fun w nw hw ↦ constant w (hg.2 w nw hw))
  intro j hj
  rw [masked_entry (j := j) masked (hj.symm ▸ hg)]
  by_cases h : j ∈ P.physical S
  · rw [Set.indicator_of_mem h]
    exact zero j (by rwa [hj])
  exact Set.indicator_of_notMem h _

end GroupOptimization.GeneralDeltaIP.WallRegion
