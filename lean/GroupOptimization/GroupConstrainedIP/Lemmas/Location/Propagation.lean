import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Charge

/-!
# Reachability around a cycle of well-linked sets
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual Finset RootedWall
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {w l : ℕ}
variable {X Z : Finset V}

theorem links (C : Chain D w l true) (i : Fin l) : ∃ L, C.join i = some L :=
  Option.isSome_iff_exists.mp ((C.existsJoin i).mpr (Or.inl rfl))

theorem propagate (C : Chain D w l true) (hl : 2 ≤ l) (h : Closed D.digraph X Z)
    (i : Fin l) (large : X.card < ((C.cluster i).I ∩ Z).card) :
    ((C.cluster (finRotate l i)).I \ Z).card ≤ X.card := by
  obtain ⟨L,hL⟩ := links C i
  obtain ⟨hs,ht⟩ := C.ends i L hL
  let A := X.filter fun v ↦ v ∈ (C.cluster i).part.nodes
  let S := univ.filter fun j ↦ (L.path j).start ∉ Z
  let T := univ.filter fun j ↦ (L.path j).start ∈ Z ∧ (L.path j).finish ∉ Z
  have hS : S.card ≤ A.card := by
    have sub : S.image (fun j ↦ (L.path j).start) ⊆ (C.cluster i).O \ Z := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨hs ▸ initial L j,(mem_filter.mp hj).2⟩
    have bound := (card_le_card sub).trans (chargeCluster (C.cluster i) h large)
    rwa [card_image_of_injective _ (injectStart L)] at bound
  have hT : T.card ≤ (X \ A).card := by
    apply touched L
    intro j hj
    obtain ⟨_,h₀,h₁⟩ := mem_filter.mp hj
    obtain ⟨v,hv,hp⟩ := blocked h (L.path j) h₀ h₁
    refine ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,hp⟩
    intro ha
    have hm := (mem_filter.mp ha).2
    rcases vertexCases _ hp with rfl|rfl|mid
    · exact h.1 _ h₀ hv
    · have hfin := terminals (C := C.cluster (finRotate l i)) (.inl (ht ▸ terminal L j))
      exact Set.disjoint_left.mp (C.apart (different hl i)) hm hfin
    · exact C.interiors i L hL j i v mid hm
  have sub : (C.cluster (finRotate l i)).I \ Z ⊆ (S ∪ T).image (fun j ↦ (L.path j).finish) := by
    intro v hv
    obtain ⟨hm,hv⟩ := mem_sdiff.mp hv
    rw [← ht] at hm
    obtain ⟨j,hu,rfl⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨j,mem_union.mpr ?_,rfl⟩
    by_cases hz : (L.path j).start ∈ Z
    · exact Or.inr (mem_filter.mpr ⟨hu,hz,hv⟩)
    · exact Or.inl (mem_filter.mpr ⟨hu,hz⟩)
  have hle := (card_le_card sub).trans (card_image_le.trans (card_union_le S T))
  rw [card_sdiff_of_subset (filter_subset _ _)] at hT
  have hs' : A.card ≤ X.card := card_filter_le ..
  unfold A at *
  omega

theorem survivor [Fintype V] (C : Chain D w l true) (hl : 2 ≤ l) (size : 3*(X.card+1) ≤ w)
    (i : Fin l) :
    ∃ v ∈ (C.cluster i).I, ∃ U, IsSCCAfter D.digraph X U ∧ 2 ≤ U.card ∧ v ∈ U := by
  by_contra! miss
  obtain ⟨Z,hz,he⟩ := cutOfSingletons
    (size.trans (C.cluster i).size.1.ge)
    (D := D.digraph) (fun x hx U hc hu ↦ by
      by_contra! hu'
      exact miss x hx U hc hu' hu)
  let W := univ.filter fun j ↦ X.card < ((C.cluster j).I ∩ Z).card
  have next (j) (hj : j ∈ W) :
      w-X.card ≤ ((C.cluster (finRotate l j)).I ∩ Z).card := by
    have h := propagate C hl hz j (mem_filter.mp hj).2
    have c := card_inter_add_card_sdiff (C.cluster (finRotate l j)).I Z
    rw [(C.cluster _).size.1] at c
    omega
  have eq : W.image (finRotate l) = W := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (by omega) (next j hj)⟩
    · rw [card_image_of_injective _ (finRotate l).injective]
  have hi : i ∈ W := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [← eq] at hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := next j hj
  omega

end GroupOptimization.GroupConstrainedIP.Location
