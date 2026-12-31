import GeneralDeltaChallenges.LinkageHalves
import GeneralDeltaIP.LinkageBarrier.Results

/-! # Cutting a saturated family at its unique contacts -/

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Traversal

theorem halves_of_split (split : Split) : Halves := by
  intro E V _ a b A B D K P cut routes count
  have hits (S) (hs : S ∈ P) : meets K S := hit a b A B D K cut S (routes.2 S hs)
  obtain ⟨p,contact⟩ := saturate K P routes.1 hits count.le
  let f (i : K) := (p i).val ∩ (D ∪ K)
  let g (i : K) := (p i).val \ D
  have live (i : K) : i.val ∈ (p i).val := by
    have mem : i.val ∈ K ∩ (p i).val := by rw [contact]; exact rfl
    exact mem.2
  have unique (i : K) (x) (hx : x ∈ (p i).val) (hk : x ∈ K) : x = i.val :=
    Set.mem_singleton_iff.mp (contact i ▸ (show x ∈ K ∩ (p i).val from ⟨hk,hx⟩))
  have apart (i j : K) (ne : i ≠ j) : Disjoint (p i).val (p j).val :=
    routes.1 (p i).property (p j).property (fun eq ↦ ne (p.injective (Subtype.ext eq)))
  have both (i : K) : whole a b (f i) ∧ whole a b (g i) :=
    split a b A B D K _ _ cut (routes.2 _ (p i).property).1 (contact i)
  have first (i : K) : i.val ∈ f i := ⟨live i,.inr i.property⟩
  have last (i : K) : i.val ∈ g i := ⟨live i,Set.disjoint_right.mp cut.apart i.property⟩
  refine ⟨f,g,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun i j ne ↦ (apart i j ne).mono Set.inter_subset_left Set.inter_subset_left
  · intro i
    obtain ⟨x,ha,hx⟩ := (routes.2 _ (p i).property).2.1
    refine ⟨(both i).1,first i,⟨x,ha,hx,cut.side ha⟩,?_⟩
    rintro y ⟨hy,hd|hk⟩
    · exact .inr hd
    exact .inl (unique i y hy hk)
  · exact fun i j ne ↦ (apart i j ne).mono Set.sdiff_subset Set.sdiff_subset
  · intro i
    obtain ⟨x,hb,hx⟩ := (routes.2 _ (p i).property).2.2
    refine ⟨(both i).2,last i,⟨x,hb,hx,Set.disjoint_right.mp cut.far hb⟩,?_⟩
    rintro y ⟨hy,out⟩
    by_cases hk : y ∈ K
    · exact .inl (unique i y hy hk)
    exact .inr (fun h ↦ h.elim out hk)
  intro i
  have union : f i ∪ g i = (p i).val := by
    refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.sdiff_subset) ?_
    intro x hx
    by_cases hd : x ∈ D
    · exact .inl ⟨hx,.inl hd⟩
    exact .inr ⟨hx,hd⟩
  refine ⟨union.symm ▸ (p i).property,Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨first i,last i⟩)⟩
  rintro x ⟨⟨hx,side⟩,_,out⟩
  exact Set.mem_singleton_iff.mpr (unique i x hx (side.resolve_left out))

end GroupOptimization.GeneralDeltaIP.Linkage
