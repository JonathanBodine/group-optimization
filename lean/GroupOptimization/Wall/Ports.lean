module

public import GroupOptimization.Wall.Reserve
import all GroupOptimization.EP.ExteriorAccess

/-!
# The exact vertex intersection of the two subgraphs

The physical arc sets are disjoint. Every input or output nail
belongs to the return band and to an adjacent radial segment
outside the band. Thus the vertex equality uses only incident
vertices, even for a return band of height one.
-/

namespace GroupOptimization.Wall

open GainGraphs WallAccess Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w b n : ℕ}
  {F R : Finset E} {A B : Finset V}

public structure Separated (D : GainMultidigraph V E G) (F R : Finset E)
    (A B : Finset V) : Prop where
  disjoint : Disjoint F R
  ports : ExteriorPorts (onArcs D F) A B
  shared : incidentVerts (onArcs D F) ∩ incidentVerts (onArcs D R) =
    (↑A : Set V) ∪ ↑B

private theorem touched {x : V} :
    x ∈ incidentVerts (onArcs D F) ↔ ∃ e ∈ F, D.src e = x ∨ D.dst e = x := by
  constructor
  · rintro (⟨e,rfl⟩ | ⟨e,rfl⟩)
    · exact ⟨_,e.property,Or.inl rfl⟩
    · exact ⟨_,e.property,Or.inr rfl⟩
  · rintro ⟨e,he,h | h⟩
    · exact Or.inl ⟨⟨e,he⟩,h⟩
    · exact Or.inr ⟨⟨e,he⟩,h⟩

public theorem Separated.union {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Finset E}
    (h : ∀ i, Separated D (S i) R A B) : Separated D (univ.biUnion S) R A B := by
  let i₀ := Classical.arbitrary ι
  refine ⟨(disjoint_biUnion_left ..).mpr (fun i _ ↦ (h i).disjoint),
    ⟨(h i₀).ports.1,?_⟩,?_⟩
  · rintro ⟨e,he⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (h i).ports.2 ⟨e,hi⟩
  · ext x
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨e,he,hx⟩ := touched.mp hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      rw [← (h i).shared]
      exact ⟨touched.mpr ⟨e,hi,hx⟩,hy⟩
    · intro hx
      rw [← (h i₀).shared] at hx
      obtain ⟨e,he,hs⟩ := touched.mp hx.1
      exact ⟨touched.mpr ⟨e,mem_biUnion.mpr ⟨i₀,mem_univ _,he⟩,hs⟩,hx.2⟩

variable [Fintype V] [Fintype E] [AddCommGroup G]

private theorem gap (j : Col w) (t : Bool) (hb : 0 < b) (hn : 0 < n) (hw : b+n < w)
    (r : Fin w) (hr : r.val = if downward j = t then b+n-1 else b) :
    ∃ s : Segment w, ¬ s.inBand b n ∧ (((r,j),t) = s.ends.1 ∨ ((r,j),t) = s.ends.2) := by
  let k := if downward j = t then b+n-1 else b-1
  let a : RowGap w := ⟨⟨k,by unfold k; split <;> omega⟩,by
    change k+1 < w
    unfold k
    split <;> omega⟩
  refine ⟨.spoke a j,?_,?_⟩
  · simp [Segment.inBand,a,nextRow,inRows,k]
    split <;> omega
  · cases t <;> cases hd : downward j <;>
      simp [Segment.ends,hd,a,k,nextRow,Fin.ext_iff] at hr ⊢ <;> omega

private theorem port_both (W : InteriorWall D w) (hb : 0 < b) (hn : 0 < n) (hw : b+n < w)
    {F : Finset E} (ho : outsideWall W b n ⊆ F) {x : V} {t : Bool}
    (hx : x ∈ WallAccess.ports W b n t univ) :
    x ∈ incidentVerts (onArcs D F) ∩ incidentVerts (Window W b n) := by
  refine ⟨touched.mpr ?_,port_incident W hn hx⟩
  obtain ⟨_,r,j,_,hr,rfl⟩ := mem_filter.mp hx
  obtain ⟨s,hs,h⟩ := gap j t hb hn hw r hr
  have visit : W.nail ((r,j),t) ∈ (W.path s).toWalk.verts := by
    rcases h with h | h
    · rw [h,← (W.ends s).1]
      exact start_mem_verts _
    · rw [h,← (W.ends s).2]
      exact finish_mem_verts _
  obtain ⟨e,he,hv⟩ := positive_walk_incidence _ (W.positive s) visit
  exact ⟨e,ho ((mem_outsideWall W b n).mpr ⟨s,hs,he⟩),hv⟩

public theorem separated [Fintype G] {K : AddSubgroup G} {p N : ℕ}
    (W : InteriorWall D w) {P : Overgroup K → Fin N → Walk D} {S : Selection D w K p N}
    (hs : MarkedPieces W P S) (hc : CleanBand S b n) :
    Separated D (exteriorArcs W S b n) (bandArcs W b n)
      (WallAccess.ports W b n true univ) (WallAccess.ports W b n false univ) := by
  obtain ⟨hp,ht⟩ := exterior_geometry W hs hc
  refine ⟨?_,hp,Set.Subset.antisymm ht ?_⟩
  · apply disjoint_left.mpr
    intro e he hi
    simp only [exteriorArcs,mem_union,mem_filter,mem_univ,true_and] at he
    rcases he with h | ⟨i,hei⟩
    · exact (mem_sdiff.mp h).2 hi
    exact marked_avoids_band W hs hc i (tail_mem_verts _ hei) (Or.inl ⟨⟨e,hi⟩,rfl⟩)
  · rintro x (hx | hx)
    all_goals exact port_both W hc.1 hc.2.1 hc.2.2.1 subset_union_left hx

end GroupOptimization.Wall
