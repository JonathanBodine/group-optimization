import GeneralDeltaIP.SignedAnchors.Basic

/-! # Anchoring is preserved by adjoining an ear -/

namespace GroupOptimization.GeneralDeltaIP.Signed

namespace EarExtension

variable {V : Type} {G : Net V} {T B S : Set V} {x y u v : V} {b : ZMod 2}

/-- Cutting first at one vertex locates the other on one of the two pieces.
Cut that piece again and discard the intervening segment. -/
theorem both (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,_,L,R,p,q,un,inter,_⟩ := ear.1.split hx
  rw [← un] at hy
  rcases hy with hy | hy
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := p.split hy
    apply Paired.symm
    apply along anchor ear f.reverse q
    · rw [← un, ← ac]
      exact Set.subset_union_left.trans Set.subset_union_left
    · rw [← un]
      exact Set.subset_union_right
    rw [Set.disjoint_left]
    intro i ia ir
    have ix : i = x := inter.subset ⟨ac.subset (.inl ia),ir⟩
    exact ne (meet.subset ⟨ix ▸ ia,g.right⟩)
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := q.split hy
    apply along anchor ear p.reverse g
    · rw [← un]
      exact Set.subset_union_left
    · rw [← un, ← ac]
      exact Set.subset_union_right.trans Set.subset_union_right
    rw [Set.disjoint_left]
    intro i il ic
    have ix : i = x := inter.subset ⟨il,ac.subset (.inr ic)⟩
    exact ne (meet.subset ⟨f.left,ix ▸ ic⟩)

/-- The new vertex can go to the first end, as the other vertex is off the ear. -/
theorem single (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (new : x ∉ B) (hy : y ∈ B) (off : y ∉ S) :
    Paired G T (B ∪ S) x y := by
  obtain ⟨p,hu,hv,_,ends⟩ := ear
  obtain ⟨_,_,L,R,f,g,un,inter,_⟩ := p.split hx
  have ls : L ⊆ S := Set.subset_union_left.trans un.subset
  apply via anchor hu hy f.reverse (Path.nil y) (ls.trans Set.subset_union_right)
    (Set.singleton_subset_iff.mpr (.inl hy))
  · exact Set.disjoint_singleton_right.mpr (fun h ↦ off (ls h))
  · intro i hi
    rcases ends ⟨ls hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have iv : i = v := eq
      have vx : v = x := inter.subset ⟨iv ▸ hi.1,g.right⟩
      exact False.elim (new (vx ▸ hv))
  · exact Set.inter_subset_left

end EarExtension

open EarExtension in
theorem earExtension : EarExtension := by
  intro V G T B anchor u v b S ear x hx y hy ne
  by_cases oldx : x ∈ B
  · by_cases oldy : y ∈ B
    · obtain ⟨s,t,i,j,A,C,hs,ht,f,g,l,r,d⟩ := anchor x oldx y oldy ne
      exact ⟨s,t,i,j,A,C,hs,ht,f,g,l.trans Set.subset_union_left,
        r.trans Set.subset_union_left,d⟩
    have ys := hy.resolve_left oldy
    by_cases xs : x ∈ S
    · exact both anchor ear xs ys ne
    · exact (single anchor ear ys oldy oldx xs).symm
  have xs := hx.resolve_left oldx
  by_cases ys : y ∈ S
  · exact both anchor ear xs ys ne
  · exact single anchor ear xs oldx (hy.resolve_right ys) ys

end GroupOptimization.GeneralDeltaIP.Signed
