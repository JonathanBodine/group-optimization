module

public import GroupOptimization.Minimization.Implications

/-!
# The interior of a membership mask

For a nonempty ring family, attach its base to a mask and take the greatest member
contained in the result. This operation preserves intersections and sends a union
to a superset of the union of the two interiors. A single table suffices for all masks.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {X Y : Finset V} {L : Finset (Finset V)} {T : Table V}

/-- A union of rows with the base, without enumerating the ring family. -/
def Table.inside (T : Table V) (X : Finset V) : Finset V :=
  T.base ∪ (Finset.univ.filter fun v ↦ T.row v ⊆ X ∪ T.base).biUnion T.row

theorem Table.inside_le (T : Table V) (X : Finset V) : T.inside X ⊆ X ∪ T.base := by
  intro v hv
  rcases Finset.mem_union.mp hv with hb | hr
  · exact Finset.mem_union_right _ hb
  · obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hw).2 hm

theorem Table.inside_mono (T : Table V) (h : X ⊆ Y) : T.inside X ⊆ T.inside Y := by
  intro v hv
  rcases Finset.mem_union.mp hv with hb | hr
  · exact Finset.mem_union_left _ hb
  · obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hr
    have hsub := (Finset.mem_filter.mp hw).2.trans (Finset.union_subset_union_left h)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hm⟩)

theorem Table.inside_union (T : Table V) (X Y : Finset V) :
    T.inside X ∪ T.inside Y ⊆ T.inside (X ∪ Y) :=
  Finset.union_subset (T.inside_mono Finset.subset_union_left)
    (T.inside_mono Finset.subset_union_right)

namespace Represents

theorem inside_mem (ht : Represents L T) (hL : UnionInterClosed L) (X : Finset V) :
    T.inside X ∈ L := by
  suffices all : ∀ S : Finset V, T.base ∪ S.biUnion T.row ∈ L from all _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using ht.base_mem
  | @insert v S hv ih =>
    rw [Finset.biUnion_insert, Finset.union_left_comm]
    exact hL.union (ht.row_mem v) ih

theorem le_inside (ht : Represents L T) (hx : X ∈ L) (h : X ⊆ Y ∪ T.base) :
    X ⊆ T.inside Y := by
  intro v hv
  obtain ⟨hr, hs⟩ := ht.row_le hx hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.trans h⟩, hr⟩)

theorem inside_eq (ht : Represents L T) (hx : X ∈ L) : T.inside X = X := by
  apply Finset.Subset.antisymm
  · exact (T.inside_le X).trans (Finset.union_subset (Finset.Subset.refl _) (ht.base_le hx))
  · exact ht.le_inside hx Finset.subset_union_left

theorem inside_inter (ht : Represents L T) (hL : UnionInterClosed L) (X Y : Finset V) :
    T.inside (X ∩ Y) = T.inside X ∩ T.inside Y := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_inter (T.inside_mono Finset.inter_subset_left)
      (T.inside_mono Finset.inter_subset_right)
  · apply ht.le_inside (hL.inter (ht.inside_mem hL X) (ht.inside_mem hL Y))
    rw [Finset.inter_union_distrib_right]
    exact Finset.inter_subset_inter (T.inside_le X) (T.inside_le Y)

theorem top (ht : Represents L T) (hx : X ∈ L) : X ⊆ T.inside Finset.univ :=
  ht.le_inside hx ((Finset.subset_univ _).trans Finset.subset_union_left)

/-- For any strict extension choose a minimum-cardinality forced row among its new
vertices. Its overlap with the old set is the same as deleting its own vertex
and projecting. This lets the algorithm bound **all** increments with two calls per row. -/
theorem row_step (ht : Represents L T) (hL : UnionInterClosed L)
    (hx : X ∈ L) (hy : Y ∈ L) (h : X ⊂ Y) :
    ∃ v, T.row v ⊆ Y ∧ X ⊂ X ∪ T.row v ∧ X ∩ T.row v = T.inside ((T.row v).erase v) := by
  obtain ⟨v, hv, hmin⟩ :=
    (Y \ X).exists_min_image (fun u ↦ (T.row u).card) (Finset.sdiff_nonempty.mpr h.2)
  obtain ⟨hvy, hvx⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvr, hry⟩ := ht.row_le hy hvy
  have strict : X ⊂ X ∪ T.row v :=
    ⟨Finset.subset_union_left, fun hh ↦ hvx (hh (Finset.mem_union_right _ hvr))⟩
  refine ⟨v, hry, strict, Finset.Subset.antisymm ?_ ?_⟩
  · apply ht.le_inside (hL.inter hx (ht.row_mem v))
    intro u hu
    obtain ⟨hux, hur⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e ↦ hvx (e ▸ hux), hur⟩)
  · let Z := T.inside ((T.row v).erase v)
    have hz : Z ∈ L := ht.inside_mem hL _
    have hzr : Z ⊆ T.row v :=
      (T.inside_le _).trans (Finset.union_subset (Finset.erase_subset ..) (ht.base_le (ht.row_mem v)))
    have hvz : v ∉ Z := by
      intro hv
      rcases Finset.mem_union.mp (T.inside_le _ hv) with he | hb
      · exact Finset.notMem_erase _ _ he
      · exact hvx (ht.base_le hx hb)
    suffices hzx : Z ⊆ X from Finset.subset_inter hzx hzr
    intro u hu
    by_contra hux
    have hul := (ht.row_le hz hu).2
    have hlt : T.row u ⊂ T.row v := ⟨hul.trans hzr, fun h ↦ hvz (hul (h hvr))⟩
    exact (Finset.card_lt_card hlt).not_ge (hmin u
      (Finset.mem_sdiff.mpr ⟨hry (hzr hu), hux⟩))

end Represents

end GroupOptimization.GroupSFM
