import GeneralDeltaIP.TerminalLast.Basic
import GeneralDeltaIP.TerminalNeighbors.Results

/-! # Enclosing all but one end of the last projected spoke

The blocked cut has enough room to include all four specified endpoints
by adding the missing ones to the gate. When no pair of spokes has a
physical sum, strength of the projection forces the last edge to touch
the cut, since otherwise its gate would not grow.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

theorem lastEnd : LastEnd := by
  rintro K _ _ _ M V _ _ S Q H e p t h fan d strong a b c cross ⟨U,sub,ne,low⟩
  let W := window S H p a b
  let G := gate W h U
  let D := support (h (a+b))
  let Z := G ∪ (D \ (U ∪ G))
  have size : Z.ncard ≤ 3 := by
    have sum := Set.ncard_inter_add_ncard_sdiff_eq_ncard D (U ∪ G)
    have four : D.ncard = 4 := cross.four
    change G.ncard < (D ∩ (U ∪ G)).ncard at low
    exact (Set.ncard_union_le _ _).trans (by omega)
  have ends : D ⊆ U ∪ Z := by
    intro i hi
    by_cases hit : i ∈ U ∪ G
    · exact hit.imp_right (fun m ↦ .inl m)
    exact .inr (.inr ⟨hi,hit⟩)
  have used : U ⊆ covered W h := sub.trans Set.sdiff_subset
  have away : Disjoint U (roots M V) := Set.disjoint_left.mpr fun _ hu ↦ (sub hu).2
  refine ⟨U,Z,⟨used,ne,size,Set.subset_union_left,ends,?_⟩,away⟩
  by_contra! large
  have upper : (support (h (p c))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.2.2)).light
  have eq := Set.eq_of_subset_of_ncard_le
    (show support (h (p c)) \ (U ∪ Z) ⊆ support (h (p c)) from Set.sdiff_subset)
    (upper.trans large)
  have miss (i) (hi : i ∈ support (h (p c))) : i ∉ U ∪ Z := (eq.symm.subset hi).2
  by_cases phys : TwoSum S H
  · have nz : h (p c) ≠ 0 := by
      intro zero
      simp [zero] at large
    obtain ⟨i,hi,hit⟩ := Last.shared fan d cross phys nz
    exact miss _ hi (ends hit)
  have free_sub : U ⊆ free (drop S e p) h := by
    intro i hi
    obtain ⟨x,hx,hit⟩ := used hi
    exact ⟨⟨x,fan.window_sub cross hx,hit⟩,(sub hi).2⟩
  have high := neighbors _ _ _ _ d (strong phys) U free_sub ne
  have same : gate (drop S e p) h U ⊆ Z := by
    rw [fan.all_drop cross]
    rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,mem⟩,off⟩
    rcases hx with rfl|inside
    · exact (miss j hit (.inl hj)).elim
    exact .inl ⟨⟨x,⟨inside,j,hj,hit⟩,mem⟩,off⟩
  exact (by decide : ¬ 4 ≤ 3) (high.trans ((Set.ncard_le_ncard same).trans size))

end GroupOptimization.GeneralDeltaIP.Terminal
